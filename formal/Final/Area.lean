import Std

/-!
# Ledger area for ordered transfers

At a node, a signed amount `x` changes the dollar ledger by `x` and advances
the activity clock by `|x|`. In a common dollar unit the amounts may be
arbitrary integers. Zero entries allow for transfers at other nodes.

The area is the trapezoid sum along the completed piecewise linear ledger.
Keeping twice the area makes the computation exact over integers. The graph
certificates below concern the leading area coefficient. The analytic
small-turnover estimate relating it to terminal prices is separate.
-/

namespace Final.Area

def net : List Int → Int
  | [] => 0
  | x :: xs => x + net xs

def activity : List Int → Int
  | [] => 0
  | x :: xs => (x.natAbs : Int) + activity xs

/-- The first leg contributes its own triangle and shifts the whole tail by x. -/
def twiceArea : List Int → Int
  | [] => 0
  | x :: xs => x * (x.natAbs : Int) + 2 * x * activity xs + twiceArea xs

/-- Forward evaluation with actual left and right ledger levels at each leg. -/
def trapezoids (initial : Int) : List Int → Int
  | [] => 0
  | x :: xs => (initial + (initial + x)) * (x.natAbs : Int) + trapezoids (initial + x) xs

theorem trapezoids_eq (xs : List Int) (initial : Int) :
    trapezoids initial xs = twiceArea xs + 2 * initial * activity xs := by
  induction xs generalizing initial with
  | nil => simp [trapezoids, twiceArea, activity]
  | cons x xs ih =>
    simp only [trapezoids, ih, twiceArea, activity, Int.mul_add, Int.add_mul, Int.mul_assoc]
    omega

theorem twiceArea_eq_trapezoids (xs : List Int) :
    twiceArea xs = trapezoids 0 xs := by
  simp [trapezoids_eq]

theorem activity_scale (xs : List Int) (k : Nat) :
    activity (xs.map fun x => (k : Int) * x) = (k : Int) * activity xs := by
  induction xs with
  | nil => simp [activity]
  | cons x xs ih => simp [activity, ih, Int.natAbs_mul, Int.mul_add]

/-- A common positive integer change of trade size multiplies area by its square. -/
theorem area_scale (xs : List Int) (k : Nat) :
    twiceArea (xs.map fun x => (k : Int) * x) = (k : Int) * k * twiceArea xs := by
  induction xs with
  | nil => simp [twiceArea]
  | cons x xs ih =>
    simp only [List.map_cons, twiceArea, ih, activity_scale, Int.natAbs_mul, Int.mul_add]
    simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem net_append (xs ys : List Int) : net (xs ++ ys) = net xs + net ys := by
  induction xs with
  | nil => simp [net]
  | cons x xs ih => simp [net, ih, Int.add_assoc]

theorem activity_append (xs ys : List Int) :
    activity (xs ++ ys) = activity xs + activity ys := by
  induction xs with
  | nil => simp [activity]
  | cons x xs ih => simp [activity, ih, Int.add_assoc]

theorem area_append (xs ys : List Int) :
    twiceArea (xs ++ ys) = twiceArea xs + twiceArea ys + 2 * net xs * activity ys := by
  induction xs with
  | nil => simp [net, twiceArea]
  | cons x xs ih =>
    simp only [List.cons_append, twiceArea, net, ih, activity_append, Int.mul_add, Int.add_mul]
    omega

theorem area_append_of_closed (xs ys : List Int) (hx : net xs = 0) :
    twiceArea (xs ++ ys) = twiceArea xs + twiceArea ys := by
  simp [area_append, hx]

theorem net_reverse (xs : List Int) : net xs.reverse = net xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.reverse_cons, net_append, ih, net, Int.add_comm]

theorem activity_reverse (xs : List Int) : activity xs.reverse = activity xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.reverse_cons, activity_append, ih, activity, Int.add_comm]

/-- Reversal changes the chronology while preserving each leg's direction. -/
theorem area_reverse (xs : List Int) :
    twiceArea xs.reverse = 2 * net xs * activity xs - twiceArea xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.reverse_cons, area_append, net_reverse, ih, twiceArea, net, activity,
      Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_zero]
    omega

theorem area_reverse_of_closed (xs : List Int) (hx : net xs = 0) :
    twiceArea xs.reverse = -twiceArea xs := by
  simp [area_reverse, hx]

/-! ## Unit transfers on labeled graphs -/

variable {V : Type} [DecidableEq V]

/-- The first vertex sells one dollar and the second buys one dollar. -/
def changeAt (i : V) (e : V × V) : Int :=
  (if i = e.2 then 1 else 0) - (if i = e.1 then 1 else 0)

def flow (i : V) (legs : List (V × V)) : List Int :=
  legs.map (changeAt i)

theorem flow_append (i : V) (xs ys : List (V × V)) :
    flow i (xs ++ ys) = flow i xs ++ flow i ys := by
  simp [flow]

theorem flow_reverse (i : V) (xs : List (V × V)) :
    flow i xs.reverse = (flow i xs).reverse := by
  simp [flow]

structure Triple (V : Type) where
  a : V
  b : V
  c : V
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c

inductive Pattern where
  | path
  | triangle
  deriving DecidableEq

def legs (p : Pattern) (t : Triple V) : List (V × V) :=
  match p with
  | .path =>
    [(t.b,t.c), (t.c,t.b), (t.b,t.c), (t.c,t.b), (t.c,t.b),
     (t.b,t.a), (t.a,t.b), (t.b,t.a), (t.a,t.b), (t.b,t.c)]
  | .triangle =>
    [(t.a,t.b), (t.b,t.c), (t.c,t.a), (t.b,t.c), (t.c,t.a),
     (t.a,t.b), (t.c,t.a), (t.a,t.b), (t.b,t.c)]

def touches (t : Triple V) (i : V) : Prop := i = t.a ∨ i = t.b ∨ i = t.c

instance (t : Triple V) (i : V) : Decidable (touches t i) := by
  unfold touches
  infer_instance

/-- A path uses both directions along a-b and b-c. The triangle uses a directed cycle. -/
def supported (E : V → V → Prop) (p : Pattern) (t : Triple V) : Prop :=
  match p with
  | .path => E t.a t.b ∧ E t.b t.a ∧ E t.b t.c ∧ E t.c t.b
  | .triangle => E t.a t.b ∧ E t.b t.c ∧ E t.c t.a

omit [DecidableEq V] in
theorem legs_allowed (E : V → V → Prop) (p : Pattern) (t : Triple V)
    (h : supported E p t) : ∀ e ∈ legs p t, E e.1 e.2 := by
  cases p <;> simp [supported, legs] at * <;> simp_all

def legCount : Pattern → Nat
  | .path => 10
  | .triangle => 9

def incident (p : Pattern) (t : Triple V) (i : V) : Int :=
  match p with
  | .path => if i = t.a then 4 else if i = t.b then 10 else if i = t.c then 6 else 0
  | .triangle => if touches t i then 6 else 0

def coefficient (p : Pattern) (t : Triple V) (i : V) : Int :=
  if touches t i then (if p = .path ∧ i = t.a then 2 else 1) else 0

/-- All three node histories are computed from the same ordered global transfers. -/
theorem block_certificate (p : Pattern) (t : Triple V) (i : V) :
    net (flow i (legs p t)) = 0 ∧
    activity (flow i (legs p t)) = incident p t i ∧
    twiceArea (flow i (legs p t)) = 2 * coefficient p t i := by
  have h : i = t.a ∨ i = t.b ∨ i = t.c ∨ (i ≠ t.a ∧ i ≠ t.b ∧ i ≠ t.c) := by
    by_cases ha : i = t.a <;> by_cases hb : i = t.b <;> by_cases hc : i = t.c <;> simp [*]
  rcases h with rfl | rfl | rfl | ⟨ha, hb, hc⟩ <;> cases p <;>
    simp [flow, changeAt, legs, incident, coefficient, touches, t.ab, t.ac, t.bc, Ne.symm t.ab,
      Ne.symm t.ac, Ne.symm t.bc, *] <;> decide

/-! ## Concatenating any finite cover, including overlapping triples -/

def plan (p : Pattern) (ts : List (Triple V)) : List (V × V) :=
  ts.flatMap (legs p)

def total (p : Pattern) (i : V) : List (Triple V) → Int
  | [] => 0
  | t :: ts => coefficient p t i + total p i ts

omit [DecidableEq V] in
theorem plan_length (p : Pattern) (ts : List (Triple V)) :
    (plan p ts).length = legCount p * ts.length := by
  induction ts with
  | nil => simp [plan]
  | cons t ts ih =>
    have hl : (legs p t).length = legCount p := by cases p <;> rfl
    simp only [plan, List.flatMap_cons, List.length_append, List.length_cons, hl,
      Nat.mul_add, Nat.mul_one] at *
    omega

omit [DecidableEq V] in
theorem plan_allowed (E : V → V → Prop) (p : Pattern) (ts : List (Triple V))
    (h : ∀ t ∈ ts, supported E p t) : ∀ e ∈ plan p ts, E e.1 e.2 := by
  intro e he
  obtain ⟨t, ht, he'⟩ := List.mem_flatMap.mp he
  exact legs_allowed E p t (h t ht) e he'

theorem plan_certificate (p : Pattern) (ts : List (Triple V)) (i : V) :
    net (flow i (plan p ts)) = 0 ∧
    twiceArea (flow i (plan p ts)) = 2 * total p i ts := by
  induction ts with
  | nil => exact ⟨rfl, rfl⟩
  | cons t ts ih =>
    have hb := block_certificate p t i
    change net (flow i (legs p t ++ plan p ts)) = 0 ∧
      twiceArea (flow i (legs p t ++ plan p ts)) = 2 * total p i (t :: ts)
    simp [flow_append, net_append, hb.1, ih.1, area_append_of_closed _ _ hb.1,
      hb.2.2, ih.2, total, Int.mul_add]

theorem coefficient_bounds (p : Pattern) (t : Triple V) (i : V) :
    0 ≤ coefficient p t i ∧ (touches t i → 0 < coefficient p t i) := by
  unfold coefficient
  split <;> simp [*]
  split <;> decide

theorem total_nonnegative (p : Pattern) (ts : List (Triple V)) (i : V) :
    0 ≤ total p i ts := by
  induction ts with
  | nil => exact Int.le_refl _
  | cons t ts ih => exact Int.add_nonneg (coefficient_bounds p t i).1 ih

theorem total_positive (p : Pattern) (ts : List (Triple V)) (i : V)
    (hc : ∃ t ∈ ts, touches t i) : 0 < total p i ts := by
  induction ts with
  | nil => simp at hc
  | cons t ts ih =>
    obtain ⟨u, hu, hit⟩ := hc
    have ht := coefficient_bounds p t i
    have hs := total_nonnegative p ts i
    rw [total]
    rcases List.mem_cons.mp hu with rfl | h
    · have := ht.2 hit
      omega
    · have := ih ⟨u, h, hit⟩
      omega

/-- A finite cover by supported paths or triangles gives simultaneous positivity.
Reversal preserves the entire multiset of directed trades and flips every area. -/
theorem cover_certificate (E : V → V → Prop) (p : Pattern) (ts : List (Triple V))
    (he : ∀ t ∈ ts, supported E p t) (hc : ∀ i, ∃ t ∈ ts, touches t i) :
    let xs := plan p ts
    xs.length = legCount p * ts.length ∧
    (∀ e ∈ xs, E e.1 e.2) ∧ xs.reverse.Perm xs ∧
    ∀ i, net (flow i xs) = 0 ∧ net (flow i xs.reverse) = 0 ∧
      activity (flow i xs.reverse) = activity (flow i xs) ∧
      0 < twiceArea (flow i xs) ∧ twiceArea (flow i xs.reverse) < 0 := by
  refine ⟨plan_length p ts, plan_allowed E p ts he, List.reverse_perm _, ?_⟩
  intro i
  obtain ⟨hnet, harea⟩ := plan_certificate p ts i
  have hpos := total_positive p ts i (hc i)
  simp [flow_reverse, net_reverse, activity_reverse, area_reverse_of_closed _ hnet,
    hnet, harea]
  omega

/-! ## Constructing a cover from component sizes -/

inductive Reach (E : V → V → Prop) (i : V) : V → Prop where
  | refl : Reach E i i
  | step {j k : V} : Reach E i j → E j k → Reach E i k

/-- The component of i has at least three distinct vertices, including i. -/
def large (E : V → V → Prop) (i : V) : Prop :=
  ∃ u v, Reach E i u ∧ Reach E i v ∧ u ≠ i ∧ v ≠ i ∧ u ≠ v

def bidirectional (E : V → V → Prop) : Prop :=
  ∀ ⦃i j⦄, E i j → E j i

omit [DecidableEq V] in
theorem first_neighbor {E : V → V → Prop} {i u : V} (r : Reach E i u) (hu : u ≠ i) :
    ∃ j, E i j ∧ j ≠ i := by
  induction r with
  | refl => exact False.elim (hu rfl)
  | @step a b _ e ih =>
    by_cases ha : a = i
    · subst a
      exact ⟨b, e, hu⟩
    · exact ih ha

omit [DecidableEq V] in
theorem path_of_exit {E : V → V → Prop} (hs : bidirectional E) {i j k : V}
    (hij : E i j) (hne : j ≠ i) (r : Reach E i k) (hki : k ≠ i) (hkj : k ≠ j) :
    ∃ t : Triple V, supported E .path t ∧ touches t i := by
  induction r with
  | refl => exact False.elim (hki rfl)
  | @step a b _ e ih =>
    by_cases hi : a = i
    · subst a
      exact ⟨⟨j, i, b, hne, Ne.symm hkj, Ne.symm hki⟩,
        ⟨hs hij, hij, e, hs e⟩, Or.inr (Or.inl rfl)⟩
    by_cases hj : a = j
    · subst a
      exact ⟨⟨i, j, b, Ne.symm hne, Ne.symm hki, Ne.symm hkj⟩,
        ⟨hij, hs hij, e, hs e⟩, Or.inl rfl⟩
    exact ih hi hj

omit [DecidableEq V] in
theorem path_through {E : V → V → Prop} (hs : bidirectional E) {i : V} (h : large E i) :
    ∃ t : Triple V, supported E .path t ∧ touches t i := by
  obtain ⟨u, v, ru, rv, hu, hv, huv⟩ := h
  obtain ⟨j, hij, hji⟩ := first_neighbor ru hu
  by_cases hju : j = u
  · subst j
    exact path_of_exit hs hij hji rv hv (Ne.symm huv)
  · exact path_of_exit hs hij hji ru hu (Ne.symm hju)

omit [DecidableEq V] in
theorem path_cover {E : V → V → Prop} (hs : bidirectional E) (h : ∀ i, large E i)
    (vs : List V) : ∃ ts : List (Triple V), ts.length = vs.length ∧
      (∀ t ∈ ts, supported E .path t) ∧ (∀ i ∈ vs, ∃ t ∈ ts, touches t i) := by
  induction vs with
  | nil => exact ⟨[], by simp⟩
  | cons i vs ih =>
    obtain ⟨ts, hl, he, hc⟩ := ih
    obtain ⟨t, ht, hit⟩ := path_through hs (h i)
    refine ⟨t :: ts, by simp [hl], ?_, ?_⟩
    · intro s hmem
      rcases List.mem_cons.mp hmem with rfl | hm
      · exact ht
      · exact he s hm
    · intro j hmem
      rcases List.mem_cons.mp hmem with rfl | hm
      · exact ⟨t, List.mem_cons_self, hit⟩
      · obtain ⟨s, hmem', hsj⟩ := hc j hm
        exact ⟨s, List.mem_cons_of_mem _ hmem', hsj⟩

/-- One ten-leg block per enumerated vertex suffices, even on trees. -/
theorem sparse_graph_certificate {E : V → V → Prop} (hs : bidirectional E)
    (vs : List V) (allVertices : ∀ i, i ∈ vs) (h : ∀ i, large E i) :
    ∃ xs : List (V × V), xs.length = 10 * vs.length ∧
      (∀ e ∈ xs, E e.1 e.2) ∧ xs.reverse.Perm xs ∧
      ∀ i, net (flow i xs) = 0 ∧ net (flow i xs.reverse) = 0 ∧
        activity (flow i xs.reverse) = activity (flow i xs) ∧
        0 < twiceArea (flow i xs) ∧ twiceArea (flow i xs.reverse) < 0 := by
  obtain ⟨ts, hl, he, hc⟩ := path_cover hs h vs
  have cert := cover_certificate E .path ts he (fun i => hc i (allVertices i))
  rw [← hl]
  exact ⟨plan .path ts, cert⟩

/-! ## Isolated vertices and two-vertex components -/

theorem activity_negate (xs : List Int) :
    activity (xs.map Neg.neg) = activity xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [activity, ih]

theorem area_negate (xs : List Int) :
    twiceArea (xs.map Neg.neg) = -twiceArea xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [twiceArea, ih, activity_negate, Int.neg_mul, Int.mul_neg]
    omega

omit [DecidableEq V] in
theorem small_component {E : V → V → Prop} {i : V} (h : ¬large E i) :
    ∃ j, Reach E i j ∧ ∀ u, Reach E i u → u = i ∨ u = j := by
  by_cases hex : ∃ j, Reach E i j ∧ j ≠ i
  · obtain ⟨j, rj, hji⟩ := hex
    refine ⟨j, rj, ?_⟩
    intro u ru
    by_cases hui : u = i
    · exact .inl hui
    · apply Or.inr
      exact Classical.byContradiction fun huj => h ⟨u, j, ru, rj, hui, hji, huj⟩
  · refine ⟨i, .refl, ?_⟩
    intro u ru
    exact Or.inl (Classical.byContradiction fun hui => hex ⟨u, ru, hui⟩)

theorem change_pair {E : V → V → Prop} (hs : bidirectional E) {i j : V}
    (rj : Reach E i j) (small : ∀ u, Reach E i u → u = i ∨ u = j)
    (e : V × V) (he : E e.1 e.2) : changeAt j e = -changeAt i e := by
  obtain ⟨a, b⟩ := e
  change E a b at he
  by_cases ha : Reach E i a
  · have hb := Reach.step ha he
    rcases small a ha with h | h <;> subst a <;>
      rcases small b hb with h' | h' <;> subst b <;>
      by_cases hij : i = j <;> simp [changeAt, hij, Ne.symm, *]
  · have hb : ¬Reach E i b := fun rb => ha (Reach.step rb (hs he))
    have hia : i ≠ a := fun h => ha (h ▸ Reach.refl)
    have hib : i ≠ b := fun h => hb (h ▸ Reach.refl)
    have hja : j ≠ a := fun h => ha (h ▸ rj)
    have hjb : j ≠ b := fun h => hb (h ▸ rj)
    simp [changeAt, hia, hib, hja, hjb]

theorem small_component_area {E : V → V → Prop} (hs : bidirectional E)
    (xs : List (V × V)) (he : ∀ e ∈ xs, E e.1 e.2) {i : V} (h : ¬large E i) :
    ∃ j, twiceArea (flow j xs) = -twiceArea (flow i xs) := by
  obtain ⟨j, rj, small⟩ := small_component h
  have hj : flow j xs = (flow i xs).map Neg.neg := by
    simp only [flow, List.map_map]
    apply List.map_congr_left
    intro e hmem
    exact change_pair hs rj small e (he e hmem)
  exact ⟨j, by rw [hj, area_negate]⟩

/-- Exact graph criterion for positive areas at every node of a closed unit history.
This statement is about areas, without any claim of a global price obstruction. -/
theorem positive_area_iff {E : V → V → Prop} (hs : bidirectional E)
    (vs : List V) (allVertices : ∀ i, i ∈ vs) :
    (∃ xs : List (V × V), (∀ e ∈ xs, E e.1 e.2) ∧
      ∀ i, net (flow i xs) = 0 ∧ 0 < twiceArea (flow i xs)) ↔ ∀ i, large E i := by
  constructor
  · rintro ⟨xs, he, h⟩ i
    apply Classical.byContradiction
    intro hi
    obtain ⟨j, hj⟩ := small_component_area hs xs he hi
    have h₁ := (h i).2
    have h₂ := (h j).2
    omega
  · intro h
    obtain ⟨xs, _, he, _, cert⟩ := sparse_graph_certificate hs vs allVertices h
    exact ⟨xs, he, fun i => ⟨(cert i).1, (cert i).2.2.2.1⟩⟩

end Final.Area
