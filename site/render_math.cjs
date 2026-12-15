// The client receives semantic MathML and typeset HTML, with no client-side TeX engine.
const katex = require("../build/katex/katex.min.js");
const fs = require("node:fs");
const input = JSON.parse(fs.readFileSync(0, "utf8"));
const results = input.map(([expression, displayMode]) => {
  try {
    return katex.renderToString(expression, {
      output: "htmlAndMathml", displayMode, throwOnError: true, trust: false,
      strict: "error", maxExpand: 1000, maxSize: 40,
    });
  } catch (err) {
    console.error(expression, err.message);
    process.exitCode = 1;
    return "";
  }
});
if (!process.exitCode) process.stdout.write(JSON.stringify(results));
