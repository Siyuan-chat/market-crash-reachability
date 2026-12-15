"""Build the actual HTML fragments and exercise the embedded data without a web server."""
import json
import math
import re
import unittest

import numpy as np

import experiments as ex


class Experiments(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = json.loads((ex.VIDEO / "verification.json").read_text("utf-8"))
        cls.page = ex.blocks(cls.report)

    def data(self, block, name):
        tag = f'<script type="application/json" id="{name}">'
        self.assertEqual(self.page[block].count(tag), 1)
        return json.loads(self.page[block].split(tag)[1].split("</script>")[0])

    def test_static_content(self):
        self.assertEqual(set(self.page), {"preview", "trades", "bound", "network", "distance"})
        self.assertIn("−1.69%", self.page["trades"])
        self.assertIn("+3.58%", self.page["trades"])
        self.assertIn("68.3772234%", self.page["bound"])
        self.assertIn("Positive second-order capacity", self.page["network"])
        self.assertIn("Exact remaining turnover · 2¢", self.page["distance"])
        self.assertEqual(sum(m.count("<polyline ") for m in self.page.values()), 6)
        self.assertIn("−1.69%", self.page["preview"])
        self.assertIn("+1.69%", self.page["preview"])
        self.assertEqual(re.findall(r"<polyline [^>]+>", self.page["preview"]),
                         re.findall(r"<polyline [^>]+>", self.page["trades"]))
        ids = re.findall(r' id="([^"]*)"', "".join(self.page.values()))
        self.assertEqual(len(set(ids)), len(ids))
        encoded = ex.json_data("x", "</script><script>")
        self.assertEqual(encoded.count("</script>"), 1)
        with self.assertRaises(ValueError):
            ex.json_data("x", math.inf)

    def test_trajectories(self):
        data = self.data("trades", "price-data")
        self.assertEqual(" ".join("ABC"[i] + "ABC"[j] for i, j in ex.EDGES),
                         "AB BC CA BC CA AB CA AB BC")
        expected = {
            ("overlap", "20"): [[-3.58, -1.69, -.12], [.12, 1.69, 3.58]],
            ("overlap", "2"): [[-3.48, -2.40, -2.91], [2.91, 2.40, 3.48]],
            ("sequential", "20"): [[-4.01, -2.56, -.39], [.39, 2.56, 4.01]],
            ("sequential", "2"): [[-4.07, -3.77, -3.47], [3.47, 3.77, 4.07]],
        }
        count = 0
        for (method, cents), ends in expected.items():
            with self.subTest(method=method, cents=cents):
                z = int(cents) / 100
                curves = np.asarray(data[method][cents])
                self.assertEqual(curves.shape, (2, 3, 541))
                count += len(curves) * len(curves[0])
                self.assertTrue(np.isfinite(curves).all() and np.all(curves > 0))
                np.testing.assert_equal(curves[:, :, 0], 1.)
                returns = (curves[:, :, -1] - 1) * (100 if cents == "20" else 10000)
                np.testing.assert_equal(returns.round(2), ends)
                for rev, prices in enumerate(curves):
                    if method == "overlap":
                        model = ex.overlap(bool(rev), z)
                        np.testing.assert_array_equal(prices.T, model["price"][::4])
                        np.testing.assert_allclose(model["orders"][-1], z, atol=1e-13, rtol=0)
                    else:
                        # Independent exact leg updates at all 60 sample points.
                        y = np.zeros(3)
                        samples = [y]
                        for a, b in (ex.EDGES[::-1] if rev else ex.EDGES):
                            sign = np.zeros(3)
                            sign[a], sign[b] = -1, 1
                            for j in range(1, 61):
                                f = math.exp(-z * j / 60)
                                samples.append(np.where(sign, f * y + sign * (1 - f), y))
                            y = samples[-1]
                        np.testing.assert_allclose(prices.T, 1 + np.array(samples), atol=1e-14, rtol=0)
        self.assertEqual(count, ex.CURVE_COUNT)
        self.assertEqual(count, 24)
        s = -10000 * np.log(np.array(data["sequential"]["2"])[0, :, -1])
        b = -10000 * math.log(data["overlap"]["2"][0][1][-1])
        np.testing.assert_allclose(s, [4.06947, 3.77392, 3.46633], atol=.000005, rtol=0)
        self.assertAlmostEqual(b, 2.40089, delta=.000005)

    def test_reference_guards(self):
        tests = self.report["math"]["derivations"]["continuous_orders"]["tests"]
        for field in ("price", "area"):
            with self.subTest(field=field):
                report = json.loads(json.dumps(self.report))
                rows = report["math"]["derivations"]["continuous_orders"]["tests"]
                i = next(i for i, row in enumerate(tests) if row["z"] == .2)
                rows[i][field][0] += 1e-7
                with self.assertRaises(AssertionError):
                    ex.trajectories(report)

    def test_all_prefixes(self):
        rows = self.data("distance", "prefix-data")
        self.assertEqual([r["leg"] for r in rows], list(range(10)))
        expected = [.028282, .059536, .059536, .047887, .047887, .028183, .029319, .029319, .020000, 0]
        run = ex.triangle(samples=1)
        for k, row in enumerate(rows):
            with self.subTest(k=k):
                self.assertAlmostEqual(row["lower"], expected[k] * 100, places=12)
                self.assertAlmostEqual(row["upper"], (9 - k) * 2, places=12)
                self.assertAlmostEqual(sum(row["net"]), 0)
                np.testing.assert_array_equal(row["net"], run["X"][k] * 100)
                np.testing.assert_array_equal(row["loss"], run["bp"][k])
        self.assertGreater(rows[1]["lower"], rows[0]["lower"])
        self.assertGreater(rows[6]["lower"], rows[5]["lower"])
        self.assertEqual(rows[8]["net"], [0, 2, -2])
        self.assertEqual(rows[9]["net"], [0, 0, 0])
        self.assertGreater(min(rows[9]["loss"]), 2)


if __name__ == "__main__":
    unittest.main()
