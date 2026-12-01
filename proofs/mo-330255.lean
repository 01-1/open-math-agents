import OMAStatements.S_mo_330255

/-!
The planar refinement in Lipin's proof for relatively functionally countable sets gives
a continuous map that is injective on the specified subset of the Hilbert cube.
See [arXiv 2403.09785](https://arxiv.org/abs/2403.09785).
-/

open Set Filter
open scoped Topology

namespace OMA.Mo330255

private abbrev Plane := ℝ × ℝ
private abbrev Profile := Plane × ℝ

private theorem exists_between_avoiding {S : Set ℝ} (hS : S.Countable)
    {a b : ℝ} (hab : a < b) : ∃ t ∈ Ioo a b, t ∉ S := by
  obtain ⟨t, ht, hts⟩ :=
    (hS.dense_compl ℝ).inter_open_nonempty (Ioo a b) isOpen_Ioo (nonempty_Ioo.mpr hab)
  exact ⟨t, ht, hts⟩

private theorem tendsto_div_two_pow (a : ℝ) :
    Tendsto (fun n : ℕ => a / (2 : ℝ) ^ n) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv, inv_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul a

private theorem uniform_limit {X : Type*} [TopologicalSpace X]
    (F : ℕ → X → Plane) (hF : ∀ n, Continuous (F n)) (ε : ℝ)
    (hstep : ∀ n x, dist (F n x) (F (n + 1) x) ≤ ε / 2 / 2 ^ n) :
    ∃ G : C(X, Plane), (∀ x, Tendsto (fun n => F n x) atTop (𝓝 (G x))) ∧
      ∀ x, dist (F 0 x) (G x) ≤ ε := by
  have hc (x : X) : CauchySeq (fun n => F n x) :=
    cauchySeq_of_le_geometric_two fun n => hstep n x
  choose g hg using fun x => cauchySeq_tendsto_of_complete (hc x)
  have hbound (n : ℕ) (x : X) : dist (F n x) (g x) ≤ ε / 2 ^ n :=
    dist_le_of_le_geometric_two_of_tendsto (fun k => hstep k x) (hg x) n
  have hu : TendstoUniformly F g atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun r hr => ?_
    filter_upwards [(tendsto_div_two_pow ε).eventually_lt_const hr] with n hn x
    rw [dist_comm]
    exact (hbound n x).trans_lt hn
  exact ⟨⟨g, hu.continuous (Eventually.of_forall hF).frequently⟩, hg,
    fun x => by simpa using hbound 0 x⟩

private structure Cell where
  region : Set Plane
  closed_region : IsClosed region
  axis : ℝ
  label : ℝ

private def Cell.empty : Cell := ⟨∅, isClosed_empty, 0, 0⟩

private def Cell.Good (c : Cell) (v : Plane) (t δ : ℝ) : Prop :=
  v ∈ interior c.region ∧ v.1 = c.axis ∧ |t - c.label| < δ

-- The closed triangle meets the horizontal line through its vertex only at that vertex.
private def wedge (b c e : ℝ) : Set Plane :=
  {v | 0 ≤ v.2 - c ∧ v.2 - c ≤ 2 * e ∧ |v.1 - b| ≤ v.2 - c}

private theorem isClosed_wedge (b c e : ℝ) : IsClosed (wedge b c e) := by
  have hx : Continuous (fun v : Plane => |v.1 - b|) := by fun_prop
  have hy : Continuous (fun v : Plane => v.2 - c) := by fun_prop
  exact (isClosed_le continuous_const hy).inter
    ((isClosed_le hy continuous_const).inter (isClosed_le hx hy))

private theorem mem_interior_wedge {b c e y : ℝ} (h₀ : 0 < y - c)
    (h₁ : y - c < 2 * e) : (b, y) ∈ interior (wedge b c e) := by
  let U : Set Plane :=
    {v | 0 < v.2 - c ∧ v.2 - c < 2 * e ∧ |v.1 - b| < v.2 - c}
  have hx : Continuous (fun v : Plane => |v.1 - b|) := by fun_prop
  have hy : Continuous (fun v : Plane => v.2 - c) := by fun_prop
  have hU : IsOpen U := (isOpen_lt continuous_const hy).inter
    ((isOpen_lt hy continuous_const).inter (isOpen_lt hx hy))
  have hUw : U ⊆ wedge b c e := fun _ hv => ⟨hv.1.le, hv.2.1.le, hv.2.2.le⟩
  apply interior_maximal hUw hU
  change 0 < y - c ∧ y - c < 2 * e ∧ |b - b| < y - c
  rw [sub_self, abs_zero]
  exact ⟨h₀, h₁, h₀⟩

private theorem wedge_subset_closedBall (b c e : ℝ) :
    wedge b c e ⊆ Metric.closedBall (b, c) (2 * e) := by
  intro v hv
  change 0 ≤ v.2 - c ∧ v.2 - c ≤ 2 * e ∧ |v.1 - b| ≤ v.2 - c at hv
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
  simpa only [Real.dist_eq, abs_of_nonneg hv.1] using ⟨hv.2.2.trans hv.2.1, hv.2.1⟩

private theorem eq_vertex_of_mem_wedge {b c e : ℝ} {v : Plane}
    (hv : v ∈ wedge b c e) (h : v.2 = c) : v.1 = b := by
  have hh := hv.2.2
  rw [h, sub_self, abs_nonpos_iff, sub_eq_zero] at hh
  exact hh

-- The clamp moves a point towards the vertical line through the vertex.
private def fold (b d : ℝ) (v : Plane) : Plane :=
  (max (v.1 - d) (min b (v.1 + d)), v.2 + max (d - |v.1 - b|) 0)

private theorem dist_fold_le (b : ℝ) {d : ℝ} (hd : 0 ≤ d) (v : Plane) :
    dist v (fold b d v) ≤ d := by
  rw [Prod.dist_eq, max_le_iff]
  constructor
  · rw [Real.dist_eq, abs_le]
    change -d ≤ v.1 - max (v.1 - d) (min b (v.1 + d)) ∧
      v.1 - max (v.1 - d) (min b (v.1 + d)) ≤ d
    constructor
    · have h : max (v.1 - d) (min b (v.1 + d)) ≤ v.1 + d :=
        max_le (by linarith) (min_le_right _ _)
      linarith
    · have := le_max_left (v.1 - d) (min b (v.1 + d))
      linarith
  · rw [Real.dist_eq, abs_le]
    change -d ≤ v.2 - (v.2 + max (d - |v.1 - b|) 0) ∧
      v.2 - (v.2 + max (d - |v.1 - b|) 0) ≤ d
    have h₀ := le_max_right (d - |v.1 - b|) 0
    have h₁ : max (d - |v.1 - b|) 0 ≤ d :=
      max_le (sub_le_self _ (abs_nonneg _)) hd
    exact ⟨by linarith, by linarith⟩

private theorem fold_zero (b : ℝ) (v : Plane) : fold b 0 v = v :=
  (dist_eq_zero.mp (le_antisymm (dist_fold_le b le_rfl v) dist_nonneg)).symm

private theorem fold_above {b d : ℝ} {v : Plane} (h : |v.1 - b| < d) :
    fold b d v = (b, v.2 + (d - |v.1 - b|)) := by
  have hi := abs_lt.mp h
  have h₁ : b ≤ v.1 + d := by linarith [hi.1]
  have h₂ : v.1 - d ≤ b := by linarith [hi.2]
  simp [fold, min_eq_left h₁, max_eq_right h₂, max_eq_left (sub_nonneg.mpr h.le)]

private theorem fold_across {b d : ℝ} {v : Plane} (hd : 0 ≤ d) (h : d < |v.1 - b|) :
    (fold b d v).2 = v.2 ∧ (fold b d v).1 ≠ b := by
  refine ⟨by simp [fold, max_eq_right (sub_nonpos.mpr h.le)], ?_⟩
  rcases lt_abs.mp h with h₁ | h₁
  · have hh : b < v.1 - d := by linarith
    exact ne_of_gt (hh.trans_le (le_max_left _ _))
  · have hh : v.1 + d < b := by linarith
    refine ne_of_lt (max_lt ?_ ((min_le_right _ _).trans_lt hh))
    change v.1 - d < b
    linarith


-- A local perturbation puts the selected profile on a new vertical segment.
private theorem graft (B : Set Profile) (hB : B.Countable) (f : C(Profile, Plane))
    (z₀ : Profile) (hz₀ : z₀ ∈ B) (U : Set Plane) (hU : IsOpen U) (hp : f z₀ ∈ U)
    (hline : ∀ z ∈ B, f z ∈ U → (f z).2 = (f z₀).2)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (g : C(Profile, Plane)) (c : Cell), c.region ⊆ U ∧
      (∀ z, dist (f z) (g z) ≤ ε) ∧
      (∀ z, f z ∉ U → g z = f z) ∧
      (∀ z, f z ∈ U → g z ∈ U) ∧
      (∀ z ∈ B, c.Good (g z) z.2 δ ∨ (g z ∉ c.region ∧ (g z).2 = (f z).2)) ∧
      c.Good (g z₀) z₀.2 δ := by
  let p := f z₀
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hU p hp
  let e := min ε (min δ (R / 4))
  have he : 0 < e := lt_min hε (lt_min hδ (by linarith))
  have heε : e ≤ ε := min_le_left _ _
  have heδ : e ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have heR : e ≤ R / 4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨b, hb, hbavoid⟩ := exists_between_avoiding (hB.image fun z => (f z).1)
    (show p.1 - e / 4 < p.1 + e / 4 by linarith)
  have hbclose : |p.1 - b| < e / 4 := by
    exact abs_lt.mpr ⟨by linarith [hb.2], by linarith [hb.1]⟩
  let w (z : Profile) : ℝ := max (min (e - dist (f z) p) (δ - |z.2 - z₀.2|)) 0
  have hw (z : Profile) : 0 ≤ w z := le_max_right _ _
  have hwe (z : Profile) : w z ≤ e :=
    max_le ((min_le_left _ _).trans (sub_le_self _ dist_nonneg)) he.le
  have hwpos (z : Profile) (h : 0 < w z) :
      dist (f z) p < e ∧ |z.2 - z₀.2| < δ := by
    simpa only [w, lt_max_iff, lt_min_iff, lt_irrefl, or_false, sub_pos] using h
  have hw₀ : w z₀ = e := by
    simp [w, p, min_eq_left heδ, max_eq_left he.le]
  obtain ⟨rate, hrate, hrateAvoid⟩ := exists_between_avoiding
    (hB.image fun z => |(f z).1 - b| / w z) (show (1 / 2 : ℝ) < 1 by norm_num)
  have hratePos : 0 < rate := by linarith [hrate.1]
  let d (z : Profile) : ℝ := rate * w z
  have hd (z : Profile) : 0 ≤ d z := mul_nonneg hratePos.le (hw z)
  have hde (z : Profile) : d z ≤ e :=
    (mul_le_of_le_one_left (hw z) hrate.2.le).trans (hwe z)
  have hdsupport (z : Profile) (h : 0 < d z) :
      dist (f z) p < e ∧ |z.2 - z₀.2| < δ :=
    hwpos z (pos_of_mul_pos_right h hratePos.le)
  have hne (z : Profile) (hz : z ∈ B) : |(f z).1 - b| ≠ d z := by
    intro heq
    by_cases hw0 : w z = 0
    · have hxb : (f z).1 = b := by
        simpa [d, hw0, abs_eq_zero, sub_eq_zero] using heq
      exact hbavoid ⟨z, hz, hxb⟩
    · exact hrateAvoid ⟨z, hz, (div_eq_iff hw0).2 heq⟩
  let g : C(Profile, Plane) := ⟨fun z => fold b (d z) (f z), by
    dsimp [fold, d, w]
    fun_prop⟩
  let c : Cell := ⟨wedge b p.2 e, isClosed_wedge b p.2 e, b, z₀.2⟩
  have hcU : c.region ⊆ U := by
    have hbp : dist (b, p.2) p < e / 4 := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨by simpa [Real.dist_eq, abs_sub_comm b p.1] using hbclose, ?_⟩
      simpa using div_pos he (by norm_num : (0 : ℝ) < 4)
    intro v hv
    apply hRU
    have hvc := wedge_subset_closedBall b p.2 e hv
    rw [Metric.mem_closedBall] at hvc
    change dist v p < R
    linarith [dist_triangle v (b, p.2) p]
  have hfg (z : Profile) : dist (f z) (g z) ≤ d z := dist_fold_le b (hd z) (f z)
  have hzU (z : Profile) (h : 0 < d z) : f z ∈ U := by
    apply hRU
    change dist (f z) p < R
    linarith [(hdsupport z h).1]
  have hzero (z : Profile) (h : d z = 0) : g z = f z := by
    change fold b (d z) (f z) = f z
    rw [h, fold_zero]
  have hstay (z : Profile) (hz : f z ∈ U) : g z ∈ U := by
    rcases (hd z).eq_or_lt with heq | hpos
    · rwa [hzero z heq.symm]
    · apply hRU
      change dist (g z) p < R
      have ht := dist_triangle (g z) (f z) p
      rw [dist_comm (g z) (f z)] at ht
      linarith [hfg z, hde z, (hdsupport z hpos).1]
  have habove (z : Profile) (hz : z ∈ B) (h : |(f z).1 - b| < d z) :
      c.Good (g z) z.2 δ := by
    have hdpos : 0 < d z := (abs_nonneg _).trans_lt h
    have hy := hline z hz (hzU z hdpos)
    have hfold : g z = (b, p.2 + (d z - |(f z).1 - b|)) := by
      change fold b (d z) (f z) = _
      rw [fold_above h, hy]
    refine ⟨?_, ?_, (hdsupport z hdpos).2⟩
    · rw [hfold]
      exact mem_interior_wedge (by linarith) (by linarith [hde z, abs_nonneg ((f z).1 - b)])
    · rw [hfold]
  have hfix (z : Profile) (hz : f z ∉ U) : g z = f z :=
    hzero z (le_antisymm (not_lt.mp (hz ∘ hzU z)) (hd z))
  refine ⟨g, c, hcU, fun z => (hfg z).trans ((hde z).trans heε), hfix, hstay, ?_, ?_⟩
  · intro z hz
    by_cases hz' : f z ∈ U
    · rcases lt_or_gt_of_ne (hne z hz) with h | h
      · exact Or.inl (habove z hz h)
      · have hacross := fold_across (hd z) h
        refine Or.inr ⟨fun hmem => hacross.2 (eq_vertex_of_mem_wedge hmem ?_), hacross.1⟩
        exact hacross.1.trans (hline z hz hz')
    · rw [hfix z hz']
      exact Or.inr ⟨fun hmem => hz' (hcU hmem), rfl⟩
  · apply habove z₀ hz₀
    change |p.1 - b| < rate * w z₀
    rw [hw₀]
    exact hbclose.trans (by nlinarith [mul_pos (sub_pos.mpr hrate.1) he])


private def Cell.Separated (P : ℕ → Cell) : Prop :=
  Pairwise (fun i j => Disjoint (P i).region (P j).region)

private theorem same_cell {P : ℕ → Cell} (hP : Cell.Separated P)
    {v : Plane} {i j : ℕ} (hi : v ∈ (P i).region) (hj : v ∈ (P j).region) : i = j := by
  by_contra h
  exact Set.disjoint_left.mp (hP h) hi hj

private def unclaimed (L : List Cell) : Set Plane := {v | ∀ c ∈ L, v ∉ c.region}

private theorem isOpen_unclaimed (L : List Cell) : IsOpen (unclaimed L) := by
  induction L with
  | nil => simp [unclaimed]
  | cons c L ih =>
      have heq : unclaimed (c :: L) = c.regionᶜ ∩ unclaimed L := by
        ext v
        constructor
        · intro h
          exact ⟨h c (List.mem_cons_self ..), fun d hd => h d (List.mem_cons_of_mem _ hd)⟩
        · rintro ⟨hc, hL⟩ d hd
          rcases List.mem_cons.mp hd with rfl | hd
          · exact hc
          · exact hL d hd
      rw [heq]
      exact c.closed_region.isOpen_compl.inter ih

private structure Sweep (B : Set Profile) (P : ℕ → Cell) (δ : ℝ) where
  map : C(Profile, Plane)
  cells : List Cell
  disjoint : cells.Pairwise (fun c e => Disjoint c.region e.region)
  nested : ∀ c ∈ cells, ∃ i, c.region ⊆ interior (P i).region
  memberships : ∀ z ∈ B, ∀ i, map z ∈ interior (P i).region ↔ z.1 ∈ interior (P i).region
  position : ∀ z ∈ B, (∃ c ∈ cells, c.Good (map z) z.2 δ) ∨
    (map z ∈ unclaimed cells ∧ ∀ i, map z ∈ interior (P i).region → (map z).2 = (P i).axis)

private structure Advance {B : Set Profile} {P : ℕ → Cell} {δ : ℝ}
    (s : Sweep B P δ) (z₀ : Profile) (ε : ℝ) where
  next : Sweep B P δ
  cell : Cell
  cells_eq : next.cells = cell :: s.cells
  close : ∀ z, dist (s.map z) (next.map z) ≤ ε
  fixed : ∀ z, s.map z ∉ unclaimed s.cells → next.map z = s.map z
  covered : ∃ c ∈ next.cells, c.Good (next.map z₀) z₀.2 δ

private theorem advance {B : Set Profile} (hB : B.Countable) {P : ℕ → Cell}
    (hP : Cell.Separated P) (hcover : ∀ z ∈ B, ∃ i, z.1 ∈ interior (P i).region)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (s : Sweep B P δ)
    {z₀ : Profile} (hz₀ : z₀ ∈ B) : Nonempty (Advance s z₀ ε) := by
  rcases s.position z₀ hz₀ with h | h
  · let s' : Sweep B P δ :=
      { map := s.map
        cells := Cell.empty :: s.cells
        disjoint := List.pairwise_cons.mpr ⟨fun _ _ => empty_disjoint _, s.disjoint⟩
        nested := fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hc
          · exact ⟨0, empty_subset _⟩
          · exact s.nested c hc
        memberships := s.memberships
        position := fun z hz => by
          rcases s.position z hz with ⟨c, hc, hgood⟩ | ⟨hout, hline⟩
          · exact Or.inl ⟨c, List.mem_cons_of_mem _ hc, hgood⟩
          · refine Or.inr ⟨fun c hc => ?_, hline⟩
            rcases List.mem_cons.mp hc with rfl | hc
            · exact notMem_empty _
            · exact hout c hc }
    refine ⟨⟨s', Cell.empty, rfl, fun z => by simpa [s'] using hε.le, fun _ _ => rfl, ?_⟩⟩
    obtain ⟨c, hc, hgood⟩ := h
    exact ⟨c, List.mem_cons_of_mem _ hc, hgood⟩
  · obtain ⟨i, hi⟩ := hcover z₀ hz₀
    let U := interior (P i).region ∩ unclaimed s.cells
    have hu₀ : s.map z₀ ∈ U := ⟨(s.memberships z₀ hz₀ i).2 hi, h.1⟩
    have hline (z : Profile) (hz : z ∈ B) (hu : s.map z ∈ U) :
        (s.map z).2 = (s.map z₀).2 := by
      rcases s.position z hz with ⟨c, hc, hgood⟩ | h'
      · exact (hu.2 c hc (interior_subset hgood.1)).elim
      · exact (h'.2 i hu.1).trans (h.2 i hu₀.1).symm
    obtain ⟨g, c, hcU, hclose, hfix, hstay, hpos, hgood₀⟩ :=
      graft B hB s.map z₀ hz₀ U (isOpen_interior.inter (isOpen_unclaimed _)) hu₀ hline hδ hε
    have hmem (z : Profile) (j : ℕ) :
        g z ∈ interior (P j).region ↔ s.map z ∈ interior (P j).region := by
      by_cases hz : s.map z ∈ U
      · have hg := hstay z hz
        constructor
        · intro hj
          have hij := same_cell hP (interior_subset hg.1) (interior_subset hj)
          subst j
          exact hz.1
        · intro hj
          have hij := same_cell hP (interior_subset hz.1) (interior_subset hj)
          subst j
          exact hg.1
      · rw [hfix z hz]
    have hout (z : Profile) (hz : s.map z ∈ unclaimed s.cells) :
        g z ∈ unclaimed s.cells := by
      by_cases hz' : s.map z ∈ U
      · exact (hstay z hz').2
      · rwa [hfix z hz']
    let s' : Sweep B P δ :=
      { map := g
        cells := c :: s.cells
        disjoint := List.pairwise_cons.mpr
          ⟨fun d hd => Set.disjoint_left.mpr fun _ hv => (hcU hv).2 d hd, s.disjoint⟩
        nested := fun d hd => by
          rcases List.mem_cons.mp hd with rfl | hd
          · exact ⟨i, fun _ hv => (hcU hv).1⟩
          · exact s.nested d hd
        memberships := fun z hz j => (hmem z j).trans (s.memberships z hz j)
        position := fun z hz => by
          rcases s.position z hz with ⟨d, hd, hgood⟩ | hp
          · have heq := hfix z (fun hu => hu.2 d hd (interior_subset hgood.1))
            exact Or.inl ⟨d, List.mem_cons_of_mem _ hd, heq.symm ▸ hgood⟩
          · rcases hpos z hz with hg | hg
            · exact Or.inl ⟨c, List.mem_cons_self .., hg⟩
            · refine Or.inr ⟨?_, fun j hj => hg.2.trans (hp.2 j ((hmem z j).mp hj))⟩
              intro d hd
              rcases List.mem_cons.mp hd with rfl | hd
              · exact hg.1
              · exact hout z hp.1 d hd }
    exact ⟨⟨s', c, rfl, hclose, fun z hz => hfix z (fun h => hz h.2),
      ⟨c, List.mem_cons_self .., hgood₀⟩⟩⟩

-- Enumerating the profiles eventually places each of them on a protected segment.
private theorem refine_profiles {B : Set Profile} (hB : B.Countable) (hne : B.Nonempty)
    {P : ℕ → Cell} (hP : Cell.Separated P)
    (hcover : ∀ z ∈ B, ∃ i, z.1 ∈ interior (P i).region)
    (hline : ∀ z ∈ B, ∀ i, z.1 ∈ interior (P i).region → z.1.2 = (P i).axis)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (g : C(Profile, Plane)) (Q : ℕ → Cell), Cell.Separated Q ∧
      (∀ j, ∃ i, (Q j).region ⊆ interior (P i).region) ∧
      (∀ z, dist z.1 (g z) ≤ ε) ∧
      (∀ z ∈ B, ∃ j, g z ∈ interior (Q j).region) ∧
      (∀ z ∈ B, ∀ j, g z ∈ interior (Q j).region → (Q j).Good (g z) z.2 δ) ∧
      (∀ z ∈ B, ∀ i, z.1 ∈ interior (P i).region → g z ∈ interior (P i).region) := by
  classical
  obtain ⟨sample, hs⟩ := hB.exists_eq_range hne
  have hsample (n : ℕ) : sample n ∈ B := hs.symm ▸ mem_range_self n
  let s₀ : Sweep B P δ :=
    { map := ⟨Prod.fst, continuous_fst⟩
      cells := []
      disjoint := List.Pairwise.nil
      nested := by simp
      memberships := fun _ _ _ => Iff.rfl
      position := fun z hz => Or.inr ⟨by simp [unclaimed], hline z hz⟩ }
  let step (n : ℕ) (s : Sweep B P δ) : Advance s (sample n) (ε / 2 / 2 ^ n) :=
    Classical.choice (advance hB hP hcover hδ (by positivity) s (hsample n))
  let S : ℕ → Sweep B P δ := Nat.rec s₀ (fun n s => (step n s).next)
  let Q : ℕ → Cell := fun n => (step n (S n)).cell
  have hcells (n : ℕ) : (S (n + 1)).cells = Q n :: (S n).cells := (step n (S n)).cells_eq
  have hlist (n : ℕ) (c : Cell) : c ∈ (S n).cells ↔ ∃ k < n, c = Q k := by
    induction n with
    | zero => simp [S, s₀]
    | succ n ih =>
      rw [hcells, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨k, hk, rfl⟩)
        · exact ⟨n, Nat.lt_succ_self n, rfl⟩
        · exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
        · exact Or.inr ⟨k, hk, rfl⟩
        · exact Or.inl rfl
  have hmono {n m : ℕ} (hm : n ≤ m) {c : Cell} (hc : c ∈ (S n).cells) :
      c ∈ (S m).cells := by
    obtain ⟨k, hk, he⟩ := (hlist n c).mp hc
    exact (hlist m c).mpr ⟨k, hk.trans_le hm, he⟩
  have hdisj : Cell.Separated Q := by
    have hordered {i j : ℕ} (hij : i < j) : Disjoint (Q j).region (Q i).region := by
      have h := (S (j + 1)).disjoint
      rw [hcells] at h
      exact (List.pairwise_cons.mp h).1 _ ((hlist j _).mpr ⟨i, hij, rfl⟩)
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hordered h).symm
    · exact hordered h
  have hnest (j : ℕ) : ∃ i, (Q j).region ⊆ interior (P i).region :=
    (S (j + 1)).nested _ (by rw [hcells]; exact List.mem_cons_self ..)
  obtain ⟨g, hg, hclose⟩ := uniform_limit (fun n => (S n).map) (fun n => (S n).map.continuous)
    ε (fun n => (step n (S n)).close)
  have heventual (z : Profile) (hz : z ∈ B) :
      ∃ n j, g z = (S (n + 1)).map z ∧ (Q j).Good (g z) z.2 δ := by
    obtain ⟨n, rfl⟩ : z ∈ range sample := hs ▸ hz
    obtain ⟨c, hc, hgood⟩ := (step n (S n)).covered
    change c ∈ (S (n + 1)).cells at hc
    change c.Good ((S (n + 1)).map (sample n)) (sample n).2 δ at hgood
    have hfuture (k : ℕ) (hk : n + 1 ≤ k) :
        (S k).map (sample n) = (S (n + 1)).map (sample n) := by
      induction hk with
      | refl => rfl
      | @step k hk ih =>
        refine ((step k (S k)).fixed _ ?_).trans ih
        intro h
        exact h c (hmono hk hc) (ih.symm ▸ interior_subset hgood.1)
    have hEq : g (sample n) = (S (n + 1)).map (sample n) :=
      tendsto_nhds_unique (hg _) (Tendsto.congr'
        (eventually_atTop.mpr ⟨n + 1, fun k hk => (hfuture k hk).symm⟩) tendsto_const_nhds)
    obtain ⟨j, _, rfl⟩ := (hlist (n + 1) c).mp hc
    exact ⟨n, j, hEq, hEq.symm ▸ hgood⟩
  refine ⟨g, Q, hdisj, hnest, hclose, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨_, j, _, hgood⟩ := heventual z hz
    exact ⟨j, hgood.1⟩
  · intro z hz j hj
    obtain ⟨_, k, _, hgood⟩ := heventual z hz
    have h := same_cell hdisj (interior_subset hj) (interior_subset hgood.1)
    rwa [h]
  · intro z hz i hi
    obtain ⟨n, _, heq, _⟩ := heventual z hz
    rw [heq]
    exact ((S (n + 1)).memberships z hz i).2 hi

private theorem countable_pair_image {X Y Z : Type*} {A : Set X} {f : X → Y} {g : X → Z}
    (hf : (f '' A).Countable) (hg : (g '' A).Countable) :
    ((fun x => (f x, g x)) '' A).Countable := by
  apply (hf.prod hg).mono
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨mem_image_of_mem f hx, mem_image_of_mem g hx⟩

private structure Charting {X : Type*} [TopologicalSpace X] (A : Set X) where
  map : C(X, Plane)
  cells : ℕ → Cell
  separated : Cell.Separated cells
  cover : ∀ x ∈ A, ∃ i, map x ∈ interior (cells i).region
  horizontal : ∀ x ∈ A, ∀ i, map x ∈ interior (cells i).region → (map x).2 = (cells i).axis

private def Cell.swap (c : Cell) : Cell :=
  ⟨Prod.swap ⁻¹' c.region, c.closed_region.preimage continuous_swap, c.axis, c.label⟩

private theorem mem_interior_swap (c : Cell) (v : Plane) :
    v ∈ interior c.swap.region ↔ v.swap ∈ interior c.region := by
  let e := Homeomorph.prodComm ℝ ℝ
  change v ∈ interior (e ⁻¹' c.region) ↔ v ∈ e ⁻¹' interior c.region
  rw [e.preimage_interior]

private theorem dist_swap (v w : Plane) : dist v.swap w.swap = dist v w := by
  simp only [Prod.dist_eq, Prod.fst_swap, Prod.snd_swap, max_comm]

private theorem refine_swapped {X : Type*} [TopologicalSpace X] {A : Set X} (hne : A.Nonempty)
    (hA : S_mo_330255.ProjectivelyCountable A) (s : Charting A)
    (u : C(X, ℝ)) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ t : Charting A,
      (∀ x, dist (s.map x) (t.map x).swap ≤ ε) ∧
      (∀ j, ∃ i, (t.cells j).swap.region ⊆ interior (s.cells i).region) ∧
      (∀ x ∈ A, ∀ i, s.map x ∈ interior (s.cells i).region →
        (t.map x).swap ∈ interior (s.cells i).region) ∧
      (∀ x ∈ A, ∀ j, t.map x ∈ interior (t.cells j).region → |u x - (t.cells j).label| < δ) := by
  let p : X → Profile := fun x => (s.map x, u x)
  let B : Set Profile := p '' A
  have hp : Continuous p := s.map.continuous.prodMk u.continuous
  have hmap : (s.map '' A).Countable :=
    countable_pair_image
      (hA _ (continuous_fst.comp s.map.continuous))
      (hA _ (continuous_snd.comp s.map.continuous))
  have hB : B.Countable := countable_pair_image hmap (hA u u.continuous)
  have hcover : ∀ z ∈ B, ∃ i, z.1 ∈ interior (s.cells i).region := by
    rintro _ ⟨x, hx, rfl⟩
    exact s.cover x hx
  have hline : ∀ z ∈ B, ∀ i, z.1 ∈ interior (s.cells i).region → z.1.2 = (s.cells i).axis := by
    rintro _ ⟨x, hx, rfl⟩
    exact s.horizontal x hx
  obtain ⟨g, Q, hQ, hnest, hclose, hcov, hpos, hstay⟩ :=
    refine_profiles hB (hne.image p) s.separated hcover hline hδ hε
  let t : Charting A :=
    { map := ⟨fun x => (g (p x)).swap, continuous_swap.comp (g.continuous.comp hp)⟩
      cells := fun j => (Q j).swap
      separated := fun _ _ hij => (hQ hij).preimage Prod.swap
      cover := fun x hx => by
        obtain ⟨j, hj⟩ := hcov (p x) (mem_image_of_mem p hx)
        exact ⟨j, (mem_interior_swap _ _).mpr (by simpa using hj)⟩
      horizontal := fun x hx j hj => by
        have hmem := (mem_interior_swap (Q j) ((g (p x)).swap)).mp hj
        rw [Prod.swap_swap] at hmem
        exact (hpos (p x) (mem_image_of_mem p hx) j hmem).2.1 }
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · intro x
    change dist (s.map x) (g (p x)).swap.swap ≤ ε
    rw [Prod.swap_swap]
    exact hclose (p x)
  · intro j
    obtain ⟨i, hi⟩ := hnest j
    refine ⟨i, fun v hv => hi ?_⟩
    change v.swap.swap ∈ (Q j).region at hv
    simpa using hv
  · intro x hx i hi
    change (g (p x)).swap.swap ∈ interior (s.cells i).region
    rw [Prod.swap_swap]
    exact hstay (p x) (mem_image_of_mem p hx) i hi
  · intro x hx j hj
    have hmem := (mem_interior_swap (Q j) ((g (p x)).swap)).mp hj
    rw [Prod.swap_swap] at hmem
    exact (hpos (p x) (mem_image_of_mem p hx) j hmem).2.2

-- Two refinements restore the original coordinate order.
private theorem refine_charting {X : Type*} [TopologicalSpace X] {A : Set X} (hne : A.Nonempty)
    (hA : S_mo_330255.ProjectivelyCountable A) (s : Charting A)
    (u : C(X, ℝ)) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ t : Charting A,
      (∀ x, dist (s.map x) (t.map x) ≤ ε) ∧
      (∀ j, ∃ i, (t.cells j).region ⊆ interior (s.cells i).region) ∧
      (∀ x ∈ A, ∀ i, s.map x ∈ interior (s.cells i).region →
        t.map x ∈ interior (s.cells i).region) ∧
      (∀ x ∈ A, ∀ j, t.map x ∈ interior (t.cells j).region → |u x - (t.cells j).label| < δ) := by
  have hhalf : 0 < ε / 2 := by positivity
  obtain ⟨s', hclose, hnest, hstay, _⟩ := refine_swapped hne hA s u hδ hhalf
  obtain ⟨t, hclose', hnest', hstay', hlabel⟩ := refine_swapped hne hA s' u hδ hhalf
  refine ⟨t, ?_, ?_, ?_, hlabel⟩
  · intro x
    have ht := dist_triangle (s.map x) (s'.map x).swap (t.map x)
    have hswap : dist (s'.map x).swap (t.map x) ≤ ε / 2 := by
      have h := hclose' x
      rw [← dist_swap (s'.map x) (t.map x).swap, Prod.swap_swap] at h
      exact h
    linarith [hclose x]
  · intro j
    obtain ⟨k, hk⟩ := hnest' j
    obtain ⟨i, hi⟩ := hnest k
    refine ⟨i, fun v hv => hi ?_⟩
    change v.swap ∈ (s'.cells k).region
    apply interior_subset
    apply hk
    change v.swap.swap ∈ (t.cells j).region
    simpa using hv
  · intro x hx i hi
    obtain ⟨k, hk⟩ := s'.cover x hx
    obtain ⟨j, hj⟩ := hnest k
    have hsj : (s'.map x).swap ∈ interior (s.cells j).region := by
      apply hj
      change (s'.map x).swap.swap ∈ (s'.cells k).region
      rw [Prod.swap_swap]
      exact interior_subset hk
    have heq : i = j :=
      same_cell s.separated (interior_subset (hstay x hx i hi)) (interior_subset hsj)
    subst j
    apply hj
    change (t.map x).swap ∈ (s'.cells k).region
    exact interior_subset (hstay' x hx k hk)

private def initial_charting {X : Type*} [TopologicalSpace X] (A : Set X) : Charting A := by
  let root : Cell := ⟨univ, isClosed_univ, 0, 0⟩
  let P (i : ℕ) := if i = 0 then root else Cell.empty
  refine ⟨⟨fun _ => (0, 0), continuous_const⟩, P, ?_, ?_, ?_⟩
  · intro i j hij
    by_cases hi : i = 0
    · have hj : j ≠ 0 := fun h => hij (hi.trans h.symm)
      simp [P, hi, hj, Cell.empty]
    · simp [P, hi, Cell.empty]
  · intro x hx
    exact ⟨0, by simp [P, root]⟩
  · intro x hx i hi
    by_cases h : i = 0 <;> simp [P, h, root, Cell.empty]

private abbrev Cube := ℕ → unitInterval

private def coordinate (n : ℕ) : C(Cube, ℝ) :=
  ⟨fun x => (x (Nat.unpair n).1 : ℝ), continuous_subtype_val.comp (continuous_apply _)⟩

-- The closed regions retain every separation made at a finite stage of the construction.
private theorem planar_injection {A : Set Cube}
    (hne : A.Nonempty) (hA : S_mo_330255.ProjectivelyCountable A) :
    ∃ F : C(Cube, Plane), InjOn F A := by
  classical
  have hex (n : ℕ) (s : Charting A) :=
    refine_charting hne hA s (coordinate n)
      (show 0 < 1 / (2 : ℝ) ^ n by positivity)
      (show 0 < (1 : ℝ) / 2 / 2 ^ n by positivity)
  let S : ℕ → Charting A := Nat.rec (initial_charting A) (fun n s => (hex n s).choose)
  have hstep (n : ℕ) := (hex n (S n)).choose_spec
  obtain ⟨F, hF, _⟩ := uniform_limit (fun n => (S n).map) (fun n => (S n).map.continuous)
    1 (fun n => (hstep n).1)
  have hlimit_cell (x : Cube) (hx : x ∈ A) (n i : ℕ)
      (hxi : (S n).map x ∈ interior ((S n).cells i).region) :
      F x ∈ ((S n).cells i).region := by
    choose j hj using fun m => (S m).cover x hx
    have hij := same_cell (S n).separated (interior_subset hxi) (interior_subset (hj n))
    subst i
    have hnested (m : ℕ) :
        ((S (m + 1)).cells (j (m + 1))).region ⊆ ((S m).cells (j m)).region := by
      obtain ⟨k, hk⟩ := (hstep m).2.1 (j (m + 1))
      have ht := (hstep m).2.2.1 x hx (j m) (hj m)
      have heq : k = j m := same_cell (S m).separated
        (interior_subset (hk (interior_subset (hj (m + 1))))) (interior_subset ht)
      subst k
      exact hk.trans interior_subset
    have hsubset (m : ℕ) (hm : n ≤ m) :
        ((S m).cells (j m)).region ⊆ ((S n).cells (j n)).region := by
      induction hm with
      | refl => exact Subset.rfl
      | @step m _ ih => exact (hnested m).trans ih
    refine ((S n).cells (j n)).closed_region.mem_of_tendsto (hF x) ?_
    exact eventually_atTop.mpr ⟨n, fun m hm => hsubset m hm (interior_subset (hj m))⟩
  refine ⟨F, ?_⟩
  intro x hx y hy he
  have hbound (n : ℕ) : |coordinate n x - coordinate n y| < (2 : ℝ) / 2 ^ n := by
    obtain ⟨i, hi⟩ := (S (n + 1)).cover x hx
    obtain ⟨j, hj⟩ := (S (n + 1)).cover y hy
    have hij := same_cell (S (n + 1)).separated
      (hlimit_cell x hx (n + 1) i hi) (he.symm ▸ hlimit_cell y hy (n + 1) j hj)
    subst j
    let r := ((S (n + 1)).cells i).label
    have h₁ : |coordinate n x - r| < (1 : ℝ) / 2 ^ n :=
      (hstep n).2.2.2 x hx i hi
    have h₂ : |coordinate n y - r| < (1 : ℝ) / 2 ^ n :=
      (hstep n).2.2.2 y hy i hj
    have hsum := abs_sub_le (coordinate n x) r (coordinate n y)
    rw [abs_sub_comm r (coordinate n y)] at hsum
    linarith [add_div (1 : ℝ) 1 ((2 : ℝ) ^ n)]
  funext k
  apply Subtype.ext
  by_contra hne'
  have ht : 0 < |(x k : ℝ) - (y k : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hne')
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_div_two_pow 2).eventually_lt_const ht)
  let n := Nat.pair k N
  have hlarge := hN n (Nat.right_le_pair k N)
  have hsmall : |(x k : ℝ) - (y k : ℝ)| < (2 : ℝ) / 2 ^ n := by
    simpa [coordinate, n, Nat.unpair_pair] using hbound n
  exact (hsmall.trans hlarge).false

private theorem projectivelyCountable_cube (A : Set Cube)
    (hA : S_mo_330255.ProjectivelyCountable A) : A.Countable := by
  by_cases hne : A.Nonempty
  · obtain ⟨F, hF⟩ := planar_injection hne hA
    have hc : (F '' A).Countable := countable_pair_image
      (hA _ (continuous_fst.comp F.continuous))
      (hA _ (continuous_snd.comp F.continuous))
    exact (mapsTo_image F A).countable_of_injOn hF hc
  · rw [not_nonempty_iff_eq_empty.mp hne]
    exact countable_empty

end OMA.Mo330255

theorem OMA.solution : type_of% @OMA.S_mo_330255.main :=
  OMA.Mo330255.projectivelyCountable_cube
