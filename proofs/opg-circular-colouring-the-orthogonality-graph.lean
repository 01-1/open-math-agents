import OMAStatements.S_opg_circular_colouring_the_orthogonality_graph

open OMA.S_opg_circular_colouring_the_orthogonality_graph

namespace OMA_opg_circular_colouring_Proof

private abbrev V3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := Metric.sphere (0 : V3) 1

/-! ### Part 1: Basic inner product, norm, and cross product on `V3` -/

private lemma inner_eq_sum (u v : V3) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_eq (u : V3) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum]
  ring

private lemma sphere_norm_one (u : S2) : ‖(u : V3)‖ = 1 := by
  have h := u.2
  simp only [S2, Metric.mem_sphere, dist_zero_right] at h
  exact h

private lemma orthoGraph_adj_iff (u v : S2) :
    orthoGraph.Adj u v ↔ inner ℝ (u : V3) (v : V3) = 0 := by
  simp only [orthoGraph, SimpleGraph.fromRel_adj, real_inner_comm (y := (u : V3)), or_self]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    intro heq
    subst heq
    have h1 : inner ℝ (u : V3) (u : V3) = 1 := by
      rw [real_inner_self_eq_norm_sq, sphere_norm_one u, one_pow]
    linarith

private noncomputable def mkV3 (x y z : ℝ) : V3 :=
  WithLp.toLp 2 ![x, y, z]

@[simp] private lemma mkV3_0 (x y z : ℝ) : mkV3 x y z 0 = x := rfl
@[simp] private lemma mkV3_1 (x y z : ℝ) : mkV3 x y z 1 = y := rfl
@[simp] private lemma mkV3_2 (x y z : ℝ) : mkV3 x y z 2 = z := rfl

private lemma v3_ext {u v : V3} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i
  fin_cases i <;> assumption

private noncomputable def cross (u v : V3) : V3 :=
  mkV3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0)

private lemma inner_cross_left (u v : V3) : inner ℝ (cross u v) u = 0 := by
  rw [inner_eq_sum]; simp only [cross, mkV3_0, mkV3_1, mkV3_2]; ring

private lemma inner_cross_right (u v : V3) : inner ℝ (cross u v) v = 0 := by
  rw [inner_eq_sum]; simp only [cross, mkV3_0, mkV3_1, mkV3_2]; ring

private lemma norm_sq_cross (u v : V3) :
    ‖cross u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - (inner ℝ u v) ^ 2 := by
  rw [norm_sq_eq, norm_sq_eq, norm_sq_eq, inner_eq_sum]
  simp only [cross, mkV3_0, mkV3_1, mkV3_2]
  ring

private lemma continuous_mkV3 {α : Type*} [TopologicalSpace α] {f g h : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun a => mkV3 (f a) (g a) (h a)) := by
  have hpi : Continuous (fun a => ![f a, g a, h a]) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact hf
    · exact hg
    · exact hh
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp hpi

private lemma continuous_coord (i : Fin 3) : Continuous (fun u : V3 => u i) :=
  (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ))

private lemma continuous_cross {α : Type*} [TopologicalSpace α] {f g : α → V3}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a => cross (f a) (g a)) := by
  have hf0 := (continuous_coord 0).comp hf
  have hf1 := (continuous_coord 1).comp hf
  have hf2 := (continuous_coord 2).comp hf
  have hg0 := (continuous_coord 0).comp hg
  have hg1 := (continuous_coord 1).comp hg
  have hg2 := (continuous_coord 2).comp hg
  exact continuous_mkV3 ((hf1.mul hg2).sub (hf2.mul hg1))
    ((hf2.mul hg0).sub (hf0.mul hg2))
    ((hf0.mul hg1).sub (hf1.mul hg0))

/-! ### Part 2: Explicit 4-coloring of `orthoGraph` (`χ_c ≤ 4`) -/

private noncomputable def canonVec (u : V3) : V3 :=
  if 0 < u 0 then u
  else if u 0 < 0 then -u
  else if 0 < u 1 then u
  else if u 1 < 0 then -u
  else if 0 < u 2 then u
  else -u

private lemma inner_canonVec_eq_zero {u v : V3} (h : inner ℝ u v = 0) :
    inner ℝ (canonVec u) (canonVec v) = 0 := by
  have hsign : ∀ w : V3, canonVec w = w ∨ canonVec w = -w := fun w => by
    unfold canonVec
    split_ifs <;> simp
  rcases hsign u with hu | hu <;> rcases hsign v with hv | hv <;> simp [hu, hv, h]

private lemma canonVec_props {u : V3} (hu : ‖u‖ = 1) :
    (0 < canonVec u 0) ∨
    (canonVec u 0 = 0 ∧ 0 < canonVec u 1) ∨
    (canonVec u 0 = 0 ∧ canonVec u 1 = 0 ∧ 0 < canonVec u 2) := by
  have hsq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    rw [← norm_sq_eq, hu, one_pow]
  unfold canonVec
  split_ifs with h1 h2 h3 h4 h5
  · left; exact h1
  · left; simp only [PiLp.neg_apply]; linarith
  · right; left; exact ⟨by linarith, h3⟩
  · right; left; simp only [PiLp.neg_apply]; exact ⟨by linarith, by linarith⟩
  · right; right; exact ⟨by linarith, by linarith, h5⟩
  · right; right
    have hu0 : u 0 = 0 := by linarith
    have hu1 : u 1 = 0 := by linarith
    have hu2 : u 2 < 0 := by nlinarith
    simp only [PiLp.neg_apply]
    exact ⟨by linarith, by linarith, by linarith⟩

private noncomputable def color4 (u : S2) : Fin 4 :=
  let v := canonVec (u : V3)
  if (0 < v 0 ∧ 0 < v 1 ∧ 0 ≤ v 2) ∨ (v 0 = 0 ∧ 0 < v 1 ∧ 0 < v 2) then 0
  else if (0 < v 0 ∧ v 1 ≤ 0 ∧ 0 < v 2) ∨ (v 0 = 0 ∧ v 1 = 0 ∧ 0 < v 2) then 1
  else if (0 ≤ v 0 ∧ 0 < v 1 ∧ v 2 < 0) ∨ (v 0 = 0 ∧ 0 < v 1 ∧ v 2 = 0) then 2
  else 3

private lemma color4_isCircularColoring : IsCircularColoring orthoGraph 4 1 color4 := by
  intro u v huv
  have hinner : inner ℝ (canonVec (u : V3)) (canonVec (v : V3)) = 0 :=
    inner_canonVec_eq_zero ((orthoGraph_adj_iff u v).1 huv)
  have hdot : canonVec (u : V3) 0 * canonVec (v : V3) 0 +
      canonVec (u : V3) 1 * canonVec (v : V3) 1 +
      canonVec (u : V3) 2 * canonVec (v : V3) 2 = 0 := by
    rwa [← inner_eq_sum]
  have hne : color4 u ≠ color4 v := by
    intro heq
    have hu := canonVec_props (sphere_norm_one u)
    have hv := canonVec_props (sphere_norm_one v)
    set a := canonVec (u : V3)
    set b := canonVec (v : V3)
    have h0 : ¬ (color4 u = 0 ∧ color4 v = 0) := by
      rintro ⟨hcu, hcv⟩
      simp only [color4] at hcu hcv
      split_ifs at hcu with ha1 <;> [skip; omega; omega; omega]
      split_ifs at hcv with hb1 <;> [skip; omega; omega; omega]
      rcases ha1 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rcases hb1 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> nlinarith
    have h1 : ¬ (color4 u = 1 ∧ color4 v = 1) := by
      rintro ⟨hcu, hcv⟩
      simp only [color4] at hcu hcv
      split_ifs at hcu with _ ha2 <;> [omega; skip; omega; omega]
      split_ifs at hcv with _ hb2 <;> [omega; skip; omega; omega]
      rcases ha2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rcases hb2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> nlinarith
    have h2 : ¬ (color4 u = 2 ∧ color4 v = 2) := by
      rintro ⟨hcu, hcv⟩
      simp only [color4] at hcu hcv
      split_ifs at hcu with _ _ ha3 <;> [omega; omega; skip; omega]
      split_ifs at hcv with _ _ hb3 <;> [omega; omega; skip; omega]
      rcases ha3 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rcases hb3 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> nlinarith
    have h3 : ¬ (color4 u = 3 ∧ color4 v = 3) := by
      rintro ⟨hcu, hcv⟩
      simp only [color4] at hcu hcv
      split_ifs at hcu with ha1 ha2 ha3 <;> [omega; omega; omega; skip]
      split_ifs at hcv with hb1 hb2 hb3 <;> [omega; omega; omega; skip]
      have ha : 0 < a 0 ∧ a 1 ≤ 0 ∧ a 2 ≤ 0 := by
        rcases hu with h | ⟨h, h'⟩ | ⟨h, h', h''⟩
        · refine ⟨h, ?_, ?_⟩
          · by_contra hgt; push Not at hgt
            by_cases hz : 0 ≤ a 2
            · exact ha1 (Or.inl ⟨h, hgt, hz⟩)
            · push Not at hz; exact ha3 (Or.inl ⟨h.le, hgt, hz⟩)
          · by_contra hgt; push Not at hgt
            have hy : a 1 ≤ 0 := by
              by_contra hgt2; push Not at hgt2; exact ha1 (Or.inl ⟨h, hgt2, hgt.le⟩)
            exact ha2 (Or.inl ⟨h, hy, hgt⟩)
        · exfalso
          rcases lt_trichotomy (a 2) 0 with hz | hz | hz
          · exact ha3 (Or.inl ⟨h.ge, h', hz⟩)
          · exact ha3 (Or.inr ⟨h, h', hz⟩)
          · exact ha1 (Or.inr ⟨h, h', hz⟩)
        · exact absurd (Or.inr ⟨h, h', h''⟩) ha2
      have hb : 0 < b 0 ∧ b 1 ≤ 0 ∧ b 2 ≤ 0 := by
        rcases hv with h | ⟨h, h'⟩ | ⟨h, h', h''⟩
        · refine ⟨h, ?_, ?_⟩
          · by_contra hgt; push Not at hgt
            by_cases hz : 0 ≤ b 2
            · exact hb1 (Or.inl ⟨h, hgt, hz⟩)
            · push Not at hz; exact hb3 (Or.inl ⟨h.le, hgt, hz⟩)
          · by_contra hgt; push Not at hgt
            have hy : b 1 ≤ 0 := by
              by_contra hgt2; push Not at hgt2; exact hb1 (Or.inl ⟨h, hgt2, hgt.le⟩)
            exact hb2 (Or.inl ⟨h, hy, hgt⟩)
        · exfalso
          rcases lt_trichotomy (b 2) 0 with hz | hz | hz
          · exact hb3 (Or.inl ⟨h.ge, h', hz⟩)
          · exact hb3 (Or.inr ⟨h, h', hz⟩)
          · exact hb1 (Or.inr ⟨h, h', hz⟩)
        · exact absurd (Or.inr ⟨h, h', h''⟩) hb2
      nlinarith
    generalize hcu : color4 u = cu
    fin_cases cu
    · exact h0 ⟨hcu, heq.symm.trans hcu⟩
    · exact h1 ⟨hcu, heq.symm.trans hcu⟩
    · exact h2 ⟨hcu, heq.symm.trans hcu⟩
    · exact h3 ⟨hcu, heq.symm.trans hcu⟩
  have hlt1 : (color4 u : ℤ) < 4 := by exact_mod_cast (color4 u).isLt
  have hlt2 : (color4 v : ℤ) < 4 := by exact_mod_cast (color4 v).isLt
  have hge1 : 0 ≤ (color4 u : ℤ) := Int.natCast_nonneg _
  have hge2 : 0 ≤ (color4 v : ℤ) := Int.natCast_nonneg _
  have hneZ : (color4 u : ℤ) ≠ (color4 v : ℤ) := by
    intro h; exact hne (Fin.ext (by omega))
  norm_num
  omega

/-! ### Part 3: Finite-union somewhere-dense lemma and 2-colorability of `N(A)` -/

private lemma exists_ball_subset_closure {X : Type*} [PseudoMetricSpace X] [Nonempty X]
    {p : ℕ} (c : X → Fin p) :
    ∃ (i₀ : Fin p) (u₀ : X) (r : ℝ), 0 < r ∧ Metric.ball u₀ r ⊆ closure {x | c x = i₀} := by
  have hcover : ∀ (s : Finset (Fin p)) (U : Set X), IsOpen U → U.Nonempty →
      U ⊆ ⋃ i ∈ s, closure {x | c x = i} →
      ∃ i ∈ s, ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ V ⊆ closure {x | c x = i} := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro U _ ⟨x, hx⟩ hsub
      have := hsub hx
      simp at this
    | @insert a s ha ih =>
      intro U hU_open hU_ne hsub
      by_cases hUa : U ⊆ closure {x | c x = a}
      · exact ⟨a, Finset.mem_insert_self a s, U, hU_open, hU_ne, hUa⟩
      · obtain ⟨x, hxU, hxa⟩ := Set.not_subset.1 hUa
        have hU'open : IsOpen (U \ closure {x | c x = a}) := hU_open.sdiff isClosed_closure
        have hU'ne : (U \ closure {x | c x = a}).Nonempty := ⟨x, hxU, hxa⟩
        have hU'sub : U \ closure {x | c x = a} ⊆ ⋃ i ∈ s, closure {x | c x = i} := by
          intro y ⟨hyU, hya⟩
          have hymem := hsub hyU
          simp only [Set.mem_iUnion, Finset.mem_insert] at hymem ⊢
          rcases hymem with ⟨i, rfl | his, hyi⟩
          · exact absurd hyi hya
          · exact ⟨i, his, hyi⟩
        obtain ⟨i, his, V, hVo, hVne, hVsub⟩ := ih (U \ closure {x | c x = a}) hU'open hU'ne hU'sub
        exact ⟨i, Finset.mem_insert_of_mem his, V, hVo, hVne, hVsub⟩
  have huniv : (Set.univ : Set X) ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin p)), closure {x | c x = i} := by
    intro x _
    simp only [Set.mem_iUnion]
    exact ⟨c x, Finset.mem_univ _, subset_closure rfl⟩
  obtain ⟨i₀, _, V, hVo, ⟨u₀, hu₀⟩, hVsub⟩ :=
    hcover Finset.univ Set.univ isOpen_univ Set.univ_nonempty huniv
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hVo u₀ hu₀
  exact ⟨i₀, u₀, r, hr, hball.trans hVsub⟩

private lemma neighborhood_two_colorable {p q : ℕ} (_hq : 1 ≤ q) (_hp : 1 ≤ p) (hpq : p < 4 * q)
    {c : S2 → Fin p} (hc : IsCircularColoring orthoGraph p q c) (i₀ : Fin p) :
    ∃ col : S2 → Bool, ∀ u v : S2,
      (∃ a : S2, c a = i₀ ∧ orthoGraph.Adj u a) →
      (∃ b : S2, c b = i₀ ∧ orthoGraph.Adj v b) →
      orthoGraph.Adj u v → col u ≠ col v := by
  let d : S2 → ℤ := fun u => ((c u : ℤ) - (i₀ : ℤ)) % (p : ℤ)
  refine ⟨fun u => decide (d u < 2 * (q : ℤ)), fun u v ⟨a, ha, hua⟩ ⟨b, hb, hvb⟩ huv => ?_⟩
  have hdu : (q : ℤ) ≤ d u ∧ d u ≤ (p : ℤ) - (q : ℤ) := by
    have := hc u a hua; rwa [ha] at this
  have hdv : (q : ℤ) ≤ d v ∧ d v ≤ (p : ℤ) - (q : ℤ) := by
    have := hc v b hvb; rwa [hb] at this
  have huv_mod : (q : ℤ) ≤ ((c u : ℤ) - (c v : ℤ)) % (p : ℤ) ∧
      ((c u : ℤ) - (c v : ℤ)) % (p : ℤ) ≤ (p : ℤ) - (q : ℤ) := hc u v huv
  have hmod_eq : ((c u : ℤ) - (c v : ℤ)) % (p : ℤ) = (d u - d v) % (p : ℤ) := by
    simp only [d]
    rw [← Int.sub_emod]
    congr 1; ring
  rw [hmod_eq] at huv_mod
  intro hcol
  have hdiff : -((q : ℤ) - 1) ≤ d u - d v ∧ d u - d v ≤ (q : ℤ) - 1 := by
    by_cases hu : d u < 2 * (q : ℤ)
    · have hv : d v < 2 * (q : ℤ) := by
        simpa [hu] using hcol.symm
      omega
    · have hv : ¬ d v < 2 * (q : ℤ) := by
        simpa [hu] using hcol.symm
      omega
  have hp_ge : 2 * (q : ℤ) ≤ (p : ℤ) := by omega
  rcases le_or_gt 0 (d u - d v) with hnn | hneg
  · have hlt : d u - d v < (p : ℤ) := by omega
    rw [Int.emod_eq_of_lt hnn hlt] at huv_mod
    omega
  · have hpos : 0 ≤ d u - d v + (p : ℤ) := by omega
    have hlt : d u - d v + (p : ℤ) < (p : ℤ) := by omega
    have hmod : (d u - d v) % (p : ℤ) = d u - d v + (p : ℤ) := by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt hpos hlt]
    rw [hmod] at huv_mod
    omega

/-! ### Part 4: Householder reflection sending `e₃ = (0, 0, 1)` to any `u₀ ∈ S2` -/

private noncomputable def e3 : V3 := mkV3 0 0 1

private lemma norm_e3 : ‖e3‖ = 1 := by
  have hsq : ‖e3‖ ^ 2 = 1 := by rw [norm_sq_eq]; norm_num [e3]
  nlinarith [norm_nonneg e3]

private noncomputable def householder (u₀ : V3) (v : V3) : V3 :=
  if u₀ = e3 then v
  else v - ((2 * inner ℝ v (u₀ - e3)) / ‖u₀ - e3‖ ^ 2) • (u₀ - e3)

private lemma householder_inner {u₀ : V3} (_hu₀ : ‖u₀‖ = 1) (v w : V3) :
    inner ℝ (householder u₀ v) (householder u₀ w) = inner ℝ v w := by
  unfold householder
  split_ifs with h
  · rfl
  · generalize hd : u₀ - e3 = d
    have hd_ne : d ≠ 0 := by rw [← hd]; exact sub_ne_zero.2 h
    have hdn : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hd_ne)
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm d w]
    simp only [conj_trivial]
    field_simp [hdn]
    ring

private lemma householder_norm {u₀ : V3} (hu₀ : ‖u₀‖ = 1) (v : V3) :
    ‖householder u₀ v‖ = ‖v‖ := by
  have hsq : ‖householder u₀ v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact householder_inner hu₀ v v
  nlinarith [norm_nonneg (householder u₀ v), norm_nonneg v]

private lemma householder_sub {u₀ : V3} (v w : V3) :
    householder u₀ (v - w) = householder u₀ v - householder u₀ w := by
  unfold householder
  split_ifs
  · rfl
  · rw [inner_sub_left, mul_sub, sub_div, sub_smul]
    abel

private lemma householder_dist {u₀ : V3} (hu₀ : ‖u₀‖ = 1) (v w : V3) :
    dist (householder u₀ v) (householder u₀ w) = dist v w := by
  rw [dist_eq_norm, dist_eq_norm, ← householder_sub, householder_norm hu₀]

private lemma householder_invol {u₀ : V3} (v : V3) :
    householder u₀ (householder u₀ v) = v := by
  unfold householder
  split_ifs with h
  · rfl
  · set d := u₀ - e3
    have hd_ne : d ≠ 0 := sub_ne_zero.2 h
    have hdn : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hd_ne)
    have hinner_d : inner ℝ (v - ((2 * inner ℝ v d) / ‖d‖ ^ 2) • d) d = -inner ℝ v d := by
      rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [conj_trivial]
      field_simp [hdn]
      ring
    rw [hinner_d, mul_neg, neg_div, neg_smul, sub_neg_eq_add, sub_add_cancel]

private lemma householder_e3 {u₀ : V3} (hu₀ : ‖u₀‖ = 1) :
    householder u₀ e3 = u₀ := by
  unfold householder
  split_ifs with h
  · exact h.symm
  · set d := u₀ - e3
    have hd_ne : d ≠ 0 := sub_ne_zero.2 h
    have hdn : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hd_ne)
    have hnorm_d : ‖d‖ ^ 2 = 2 - 2 * inner ℝ e3 u₀ := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [d, inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq, hu₀, norm_e3,
        real_inner_comm u₀ e3]
      ring
    have hinner_e3 : inner ℝ e3 d = inner ℝ e3 u₀ - 1 := by
      simp only [d, inner_sub_right, real_inner_self_eq_norm_sq, norm_e3, one_pow]
    have hcoeff : (2 * inner ℝ e3 d) / ‖d‖ ^ 2 = -1 := by
      rw [hinner_e3, hnorm_d]
      have hne : 2 - 2 * inner ℝ e3 u₀ ≠ 0 := by rwa [← hnorm_d]
      have hne1 : 1 - inner ℝ e3 u₀ ≠ 0 := fun h0 => hne (by linarith)
      field_simp [hne, hne1]
      ring
    rw [hcoeff, neg_one_smul, sub_neg_eq_add]
    simp only [d, add_sub_cancel]

/-! ### Part 5: Explicit polynomial odd-cycle map & exact Jordan-block evaluation -/

private noncomputable def rotZ (v : V3) : V3 := mkV3 (-v 1) (v 0) (v 2)
private noncomputable def rotZInv (v : V3) : V3 := mkV3 (v 1) (-v 0) (v 2)

private lemma rotZ_rotZInv (v : V3) : rotZ (rotZInv v) = v := by
  apply v3_ext <;> simp [rotZ, rotZInv]

private lemma rotZ_cross (u v : V3) : cross (rotZ u) (rotZ v) = rotZ (cross u v) := by
  apply v3_ext <;> simp [rotZ, cross] <;> ring

private lemma rotZ_four (v : V3) : rotZ^[4] v = v := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  apply v3_ext <;> simp [rotZ]

private lemma rotZ_four_mul (n : ℕ) (v : V3) : rotZ^[4 * n] v = v := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : 4 * (n + 1) = 4 + 4 * n := by omega
    rw [this, Function.iterate_add_apply, ih, rotZ_four]

private noncomputable def Ftilde (s c : ℝ) (v : V3) : V3 :=
  mkV3 (v 2 * s - v 0 * c) (-(v 1 * c)) (-(v 1 * s))

private lemma Ftilde_eq_rotZInv_cross (s c : ℝ) (v : V3) :
    Ftilde s c v = rotZInv (cross v (mkV3 s 0 c)) := by
  apply v3_ext <;> (simp [Ftilde, rotZInv, cross]; try ring)

private lemma Ftilde_iter_formula {s c : ℝ} (hc : c ≠ 0) (t : ℝ) (m : ℕ) :
    (Ftilde s c)^[m + 1] (mkV3 1 t 0) =
      mkV3 ((-c) ^ m * (-c + (m : ℝ) * (s ^ 2 / c) * t))
        ((-c) ^ m * (-t * c)) ((-c) ^ m * (-t * s)) := by
  induction m with
  | zero =>
    apply v3_ext <;> (simp [Ftilde]; try ring)
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    apply v3_ext
    · simp only [Ftilde, mkV3_0, mkV3_1, mkV3_2, pow_succ, Nat.cast_add, Nat.cast_one]
      field_simp [hc]; ring
    · simp only [Ftilde, mkV3_0, mkV3_1, mkV3_2, pow_succ]
      ring
    · simp only [Ftilde, mkV3_0, mkV3_1, mkV3_2, pow_succ]
      ring

private noncomputable def e1Of (a₀ : V3) : V3 := mkV3 (a₀ 2) 0 (-a₀ 0)
private noncomputable def e2Of (a₀ : V3) : V3 := cross a₀ (e1Of a₀)
private noncomputable def w0Of (a₀ : V3) (t : ℝ) : V3 := e1Of a₀ + t • e2Of a₀

private lemma inner_w0Of (a₀ : V3) (t : ℝ) : inner ℝ (w0Of a₀ t) a₀ = 0 := by
  rw [w0Of, inner_add_left, inner_smul_left]
  have h1 : inner ℝ (e1Of a₀) a₀ = 0 := by
    rw [inner_eq_sum]; simp [e1Of]; ring
  have h2 : inner ℝ (e2Of a₀) a₀ = 0 := inner_cross_left a₀ (e1Of a₀)
  simp [h1, h2]

private lemma w0Of_ne_zero {a₀ : V3} (ha₀ : 0 < a₀ 2) (t : ℝ) : w0Of a₀ t ≠ 0 := by
  intro h0
  have h1 : inner ℝ (e2Of a₀) (e1Of a₀) = 0 := inner_cross_right a₀ (e1Of a₀)
  have h2 : inner ℝ (e1Of a₀) (e2Of a₀) = 0 := by rw [real_inner_comm]; exact h1
  have hsq : ‖w0Of a₀ t‖ ^ 2 = ‖e1Of a₀‖ ^ 2 + t ^ 2 * ‖e2Of a₀‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, w0Of, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h1, h2]
    simp only [conj_trivial]
    ring
  rw [h0, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hsq
  have he1 : 0 < ‖e1Of a₀‖ ^ 2 := by
    rw [norm_sq_eq]; simp only [e1Of, mkV3_0, mkV3_1, mkV3_2]; nlinarith
  nlinarith [sq_nonneg t, sq_nonneg ‖e2Of a₀‖]

private lemma w0Of_e3 (t : ℝ) : w0Of e3 t = mkV3 1 t 0 := by
  apply v3_ext <;> simp [w0Of, e1Of, e2Of, e3, cross]

private noncomputable def wChain {N : ℕ} (a : Fin (N + 1) → V3) (t : ℝ) :
    ∀ j : ℕ, j ≤ N → V3
  | 0, _ => w0Of (a 0) t
  | j + 1, hj => cross (wChain a t j (Nat.le_of_succ_le hj)) (a ⟨j + 1, Nat.lt_succ_of_le hj⟩)

private lemma wChain_ortho_a {N : ℕ} (a : Fin (N + 1) → V3) (t : ℝ) :
    ∀ (j : ℕ) (hj : j ≤ N), inner ℝ (wChain a t j hj) (a ⟨j, Nat.lt_succ_of_le hj⟩) = 0
  | 0, _ => inner_w0Of (a 0) t
  | _ + 1, _ => inner_cross_right _ _

private lemma wChain_ortho_prev {N : ℕ} (a : Fin (N + 1) → V3) (t : ℝ)
    (j : ℕ) (hj : j + 1 ≤ N) :
    inner ℝ (wChain a t (j + 1) hj) (wChain a t j (Nat.le_of_succ_le hj)) = 0 :=
  inner_cross_left _ _

private lemma wChain_ne_zero {N : ℕ} {a : Fin (N + 1) → V3}
    (ha_norm : ∀ i, ‖a i‖ = 1)
    (ha_ball : ∀ i, dist (a i) e3 < 1 / 2)
    (t : ℝ) :
    ∀ (j : ℕ) (hj : j ≤ N), wChain a t j hj ≠ 0
  | 0, _ => by
    have hpos : 0 < (a 0) 2 := by
      have hdist : ‖a 0 - e3‖ < 1 / 2 := by simpa [dist_eq_norm] using ha_ball 0
      have hsq : ‖a 0 - e3‖ ^ 2 < 1 / 4 := by nlinarith [norm_nonneg (a 0 - e3)]
      rw [norm_sq_eq] at hsq
      simp only [PiLp.sub_apply, e3, mkV3_0, mkV3_1, mkV3_2] at hsq
      nlinarith
    exact w0Of_ne_zero hpos t
  | j + 1, hj => by
    have hprev_ne := wChain_ne_zero ha_norm ha_ball t j (Nat.le_of_succ_le hj)
    have hprev_orth := wChain_ortho_a a t j (Nat.le_of_succ_le hj)
    set w := wChain a t j (Nat.le_of_succ_le hj)
    set aj := a ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩
    set aj1 := a ⟨j + 1, Nat.lt_succ_of_le hj⟩
    have hdist : ‖aj1 - aj‖ < 1 := by
      have h1 := ha_ball ⟨j + 1, Nat.lt_succ_of_le hj⟩
      have h2 := ha_ball ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩
      have htri := dist_triangle_right aj1 aj e3
      rw [dist_eq_norm] at htri
      linarith
    have hinner_eq : inner ℝ w aj1 = inner ℝ w (aj1 - aj) := by
      rw [inner_sub_right, hprev_orth, sub_zero]
    have hcs : |inner ℝ w aj1| ≤ ‖w‖ * ‖aj1 - aj‖ := by
      rw [hinner_eq]
      exact abs_real_inner_le_norm w (aj1 - aj)
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hprev_ne
    have hlt : |inner ℝ w aj1| < ‖w‖ := by nlinarith
    have hsq_lt : (inner ℝ w aj1) ^ 2 < ‖w‖ ^ 2 := by
      have habs : (inner ℝ w aj1) ^ 2 = |inner ℝ w aj1| ^ 2 := (sq_abs _).symm
      rw [habs]
      nlinarith [abs_nonneg (inner ℝ w aj1)]
    have hcross_pos : 0 < ‖cross w aj1‖ ^ 2 := by
      rw [norm_sq_cross, ha_norm ⟨j + 1, Nat.lt_succ_of_le hj⟩, one_pow, mul_one]
      linarith
    intro h0
    change cross w aj1 = 0 at h0
    rw [h0, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hcross_pos
    linarith

private lemma continuous_wChain {N : ℕ} :
    ∀ (j : ℕ) (hj : j ≤ N),
      Continuous (fun p : (Fin (N + 1) → V3) × ℝ => wChain p.1 p.2 j hj)
  | 0, _ => by
    have ha0 : Continuous (fun p : (Fin (N + 1) → V3) × ℝ => p.1 0) :=
      (continuous_apply 0).comp continuous_fst
    have he1 : Continuous (fun p : (Fin (N + 1) → V3) × ℝ => e1Of (p.1 0)) :=
      continuous_mkV3 ((continuous_coord 2).comp ha0) continuous_const
        ((continuous_coord 0).comp ha0).neg
    have he2 : Continuous (fun p : (Fin (N + 1) → V3) × ℝ => e2Of (p.1 0)) :=
      continuous_cross ha0 he1
    exact he1.add (continuous_snd.smul he2)
  | j + 1, hj => by
    have hprev := continuous_wChain j (Nat.le_of_succ_le hj)
    have ha : Continuous (fun p : (Fin (N + 1) → V3) × ℝ => p.1 ⟨j + 1, Nat.lt_succ_of_le hj⟩) :=
      (continuous_apply _).comp continuous_fst
    exact continuous_cross hprev ha

private noncomputable def idealA (N : ℕ) (s c : ℝ) (i : Fin (N + 1)) : V3 :=
  match i.1 with
  | 0 => e3
  | j + 1 => rotZ^[j] (mkV3 s 0 c)

private lemma wChain_idealA {N : ℕ} (s c t : ℝ) :
    ∀ (j : ℕ) (hj : j ≤ N),
      wChain (idealA N s c) t j hj = rotZ^[j] ((Ftilde s c)^[j] (mkV3 1 t 0))
  | 0, _ => by
    simp only [wChain, idealA, Function.iterate_zero_apply]
    exact w0Of_e3 t
  | j + 1, hj => by
    have ih := wChain_idealA s c t j (Nat.le_of_succ_le hj)
    change cross (wChain (idealA N s c) t j (Nat.le_of_succ_le hj)) (rotZ^[j] (mkV3 s 0 c)) = _
    rw [ih]
    have hcomm : ∀ m (u v : V3), cross (rotZ^[m] u) (rotZ^[m] v) = rotZ^[m] (cross u v) := by
      intro m u v
      induction m with
      | zero => rfl
      | succ m ihm =>
        simp only [Function.iterate_succ_apply']
        rw [rotZ_cross, ihm]
    rw [hcomm, Function.iterate_succ_apply rotZ j, Function.iterate_succ_apply' (Ftilde s c) j,
      Ftilde_eq_rotZInv_cross, rotZ_rotZInv]

private lemma G_idealA_zero {n : ℕ} (hn : 1 ≤ n) {s c : ℝ} (hc : 0 < c) :
    0 < inner ℝ (wChain (idealA (2 * (2 * n)) s c) 0 (2 * (2 * n)) le_rfl)
      (w0Of (idealA (2 * (2 * n)) s c 0) 0) := by
  have h0 : w0Of (idealA (2 * (2 * n)) s c 0) 0 = mkV3 1 0 0 := by
    simp only [idealA]; exact w0Of_e3 0
  have h4n : 2 * (2 * n) = 4 * n := by omega
  rw [wChain_idealA, h0, h4n, rotZ_four_mul]
  have hsub : 4 * n = (4 * n - 1) + 1 := by omega
  rw [hsub, Ftilde_iter_formula hc.ne', inner_eq_sum]
  simp only [mkV3_0, mkV3_1, mkV3_2, mul_zero, add_zero, mul_one]
  have heven : Even (4 * n) := ⟨2 * n, by omega⟩
  have hpow : (-c) ^ (4 * n - 1) * (-c) = c ^ (4 * n) := by
    calc (-c) ^ (4 * n - 1) * (-c) = (-c) ^ ((4 * n - 1) + 1) := (pow_succ (-c) _).symm
      _ = (-c) ^ (4 * n) := by rw [← hsub]
      _ = c ^ (4 * n) := heven.neg_pow c
  rw [hpow]
  positivity

private lemma G_idealA_one {n : ℕ} (hn : 1 ≤ n) {s c : ℝ} (hc : 0 < c)
    (hcond : 2 * c ^ 2 < ((4 * n - 1 : ℕ) : ℝ) * s ^ 2) :
    inner ℝ (wChain (idealA (2 * (2 * n)) s c) 1 (2 * (2 * n)) le_rfl)
      (w0Of (idealA (2 * (2 * n)) s c 0) 1) < 0 := by
  have h1 : w0Of (idealA (2 * (2 * n)) s c 0) 1 = mkV3 1 1 0 := by
    simp only [idealA]; exact w0Of_e3 1
  have h4n : 2 * (2 * n) = 4 * n := by omega
  rw [wChain_idealA, h1, h4n, rotZ_four_mul]
  have hsub : 4 * n = (4 * n - 1) + 1 := by omega
  rw [hsub, Ftilde_iter_formula hc.ne', inner_eq_sum]
  simp only [mkV3_0, mkV3_1, mkV3_2, mul_one, mul_zero, add_zero, neg_one_mul]
  have hodd : Odd (4 * n - 1) := ⟨2 * n - 1, by omega⟩
  have hneg : (-c) ^ (4 * n - 1) = -(c ^ (4 * n - 1)) := hodd.neg_pow c
  have hcpow : 0 < c ^ (4 * n - 1) := pow_pos hc _
  have hbracket : 0 < -c + ((4 * n - 1 : ℕ) : ℝ) * (s ^ 2 / c) + -c := by
    have : 2 * c < ((4 * n - 1 : ℕ) : ℝ) * (s ^ 2 / c) := by
      rw [mul_div_assoc', lt_div_iff₀ hc]
      nlinarith
    linarith
  have hfact : (-c) ^ (4 * n - 1) * (-c + ((4 * n - 1 : ℕ) : ℝ) * (s ^ 2 / c)) +
      (-c) ^ (4 * n - 1) * -c =
      -(c ^ (4 * n - 1)) * (-c + ((4 * n - 1 : ℕ) : ℝ) * (s ^ 2 / c) + -c) := by
    rw [hneg]; ring
  rw [hfact]
  nlinarith

/-! ### Part 6: Finding an odd cycle in `N(A)` for any somewhere-dense `A ⊆ S2` -/

private lemma idealA_norm {N : ℕ} {s c : ℝ} (hsc : s ^ 2 + c ^ 2 = 1) (i : Fin (N + 1)) :
    ‖idealA N s c i‖ = 1 := by
  unfold idealA
  cases i.1 with
  | zero => exact norm_e3
  | succ j =>
    have hrot_norm : ∀ m (w : V3), ‖rotZ^[m] w‖ = ‖w‖ := by
      intro m w
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [Function.iterate_succ_apply']
        have h1 : ‖rotZ (rotZ^[m] w)‖ ^ 2 = ‖rotZ^[m] w‖ ^ 2 := by
          rw [norm_sq_eq, norm_sq_eq]; simp [rotZ]; ring
        nlinarith [norm_nonneg (rotZ (rotZ^[m] w)), norm_nonneg (rotZ^[m] w)]
    rw [hrot_norm]
    have hsq : ‖mkV3 s 0 c‖ ^ 2 = 1 := by
      rw [norm_sq_eq]; simp only [mkV3_0, mkV3_1, mkV3_2]; nlinarith
    nlinarith [norm_nonneg (mkV3 s 0 c)]

private lemma idealA_dist {N : ℕ} {s c r' : ℝ} (hr' : 0 < r') (hs : s = r' / 4)
    (hc_pos : 0 < c) (hsc : s ^ 2 + c ^ 2 = 1) (i : Fin (N + 1)) :
    dist (idealA N s c i) e3 < r' / 2 := by
  unfold idealA
  cases i.1 with
  | zero =>
    rw [dist_self]; positivity
  | succ j =>
    have hrot_dist : ∀ m (w : V3), dist (rotZ^[m] w) e3 = dist w e3 := by
      intro m w
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [Function.iterate_succ_apply']
        rw [dist_eq_norm, dist_eq_norm] at ihm ⊢
        have h1 : ‖rotZ (rotZ^[m] w) - e3‖ ^ 2 = ‖rotZ^[m] w - e3‖ ^ 2 := by
          rw [norm_sq_eq, norm_sq_eq]; simp [rotZ, e3]; ring
        nlinarith [norm_nonneg (rotZ (rotZ^[m] w) - e3), norm_nonneg (rotZ^[m] w - e3)]
    rw [hrot_dist, dist_eq_norm]
    have hsq : ‖mkV3 s 0 c - e3‖ ^ 2 < (r' / 2) ^ 2 := by
      rw [norm_sq_eq]
      simp only [PiLp.sub_apply, e3, mkV3_0, mkV3_1, mkV3_2]
      have hs_pos : 0 < s := by rw [hs]; positivity
      have h1 : s ^ 2 + (c - 1) ^ 2 = 2 * (1 - c) := by nlinarith
      have h2 : (1 - c) * (1 + c) = s ^ 2 := by nlinarith
      have h1c : 0 < 1 - c := by nlinarith
      have h3 : 1 < 1 + c := by linarith
      have h4 : 2 * (1 - c) < 2 * s ^ 2 := by nlinarith
      have h5 : (r' / 2) ^ 2 = 4 * s ^ 2 := by rw [hs]; ring
      nlinarith
    nlinarith [norm_nonneg (mkV3 s 0 c - e3)]

private noncomputable def unitReflect (u₀ : S2) (w : V3) (hw : w ≠ 0) : S2 :=
  ⟨householder (u₀ : V3) ((‖w‖)⁻¹ • w), by
    have hw_pos : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
    simp only [S2, Metric.mem_sphere, dist_zero_right,
      householder_norm (sphere_norm_one u₀), norm_smul, norm_inv, norm_norm]
    field_simp [hw_pos]⟩

private lemma odd_cycle_of_zero {A : Set S2} {u₀ : S2} {N : ℕ}
    {b : Fin (2 * N + 1) → S2} (hbA : ∀ i, b i ∈ A)
    {a : Fin (2 * N + 1) → V3} (ha_eq : ∀ i, a i = householder (u₀ : V3) (b i : V3))
    (ha_ball : ∀ i, dist (a i) e3 < 1 / 2)
    {tStar : ℝ} (htStar : inner ℝ (wChain a tStar (2 * N) le_rfl) (w0Of (a 0) tStar) = 0) :
    ∃ v : Fin (2 * N + 1) → S2,
      (∀ i, ∃ a ∈ A, orthoGraph.Adj (v i) a) ∧
      (∀ i : Fin (2 * N), orthoGraph.Adj (v i.castSucc) (v i.succ)) ∧
      orthoGraph.Adj (v ⟨2 * N, by omega⟩) (v 0) := by
  have ha_norm : ∀ i, ‖a i‖ = 1 := fun i => by
    rw [ha_eq i, householder_norm (sphere_norm_one u₀), sphere_norm_one]
  let v : Fin (2 * N + 1) → S2 := fun i =>
    unitReflect u₀ (wChain a tStar i.1 (Nat.lt_succ_iff.1 i.2))
      (wChain_ne_zero ha_norm ha_ball tStar i.1 (Nat.lt_succ_iff.1 i.2))
  refine ⟨v, ?_, ?_, ?_⟩
  · intro i
    refine ⟨b i, hbA i, ?_⟩
    rw [orthoGraph_adj_iff]
    have hbi : (b i : V3) = householder (u₀ : V3) (a i) := by
      rw [ha_eq i, householder_invol]
    dsimp only [v, unitReflect]
    rw [hbi, householder_inner (sphere_norm_one u₀), inner_smul_left]
    have horth := wChain_ortho_a a tStar i.1 (Nat.lt_succ_iff.1 i.2)
    have hi_eq : (⟨i.1, Nat.lt_succ_of_le (Nat.lt_succ_iff.1 i.2)⟩ : Fin (2 * N + 1)) = i := rfl
    rw [hi_eq] at horth
    rw [horth, mul_zero]
  · intro i
    rw [orthoGraph_adj_iff]
    dsimp only [v, unitReflect]
    rw [householder_inner (sphere_norm_one u₀), inner_smul_left, inner_smul_right]
    have horth := wChain_ortho_prev a tStar i.1 i.2
    rw [real_inner_comm] at horth
    simp only [Fin.val_castSucc, Fin.val_succ]
    rw [horth, mul_zero, mul_zero]
  · rw [orthoGraph_adj_iff]
    dsimp only [v, unitReflect]
    rw [householder_inner (sphere_norm_one u₀), inner_smul_left, inner_smul_right]
    change _ * (_ * inner ℝ (wChain a tStar (2 * N) le_rfl) (w0Of (a 0) tStar)) = 0
    rw [htStar, mul_zero, mul_zero]

private noncomputable def Gmap (M : ℕ) (a : Fin (M + 1) → V3) (t : ℝ) : ℝ :=
  inner ℝ (wChain a t M le_rfl) (w0Of (a 0) t)

private lemma continuous_Gmap (M : ℕ) :
    Continuous (fun p : (Fin (M + 1) → V3) × ℝ => Gmap M p.1 p.2) :=
  Continuous.inner (continuous_wChain M le_rfl) (continuous_wChain 0 (Nat.zero_le _))

private lemma exists_ball_pos_of_continuous {M : ℕ} {f : (Fin (M + 1) → V3) → ℝ}
    (hf : Continuous f) {a₀ : Fin (M + 1) → V3} (hpos : 0 < f a₀) :
    ∃ ε > 0, ∀ a : Fin (M + 1) → V3, (∀ i, dist (a i) (a₀ i) < ε) → 0 < f a := by
  have hmem : f ⁻¹' Set.Ioi 0 ∈ nhds a₀ := hf.continuousAt (Ioi_mem_nhds hpos)
  rw [nhds_pi, Filter.mem_pi'] at hmem
  rcases hmem with ⟨s, t, ht, hsub⟩
  have hball : ∀ i : Fin (M + 1), ∃ δ > 0, Metric.ball (a₀ i) δ ⊆ t i :=
    fun i => Metric.mem_nhds_iff.1 (ht i)
  choose δ hδ_pos hδ_sub using hball
  have hne : (Finset.univ : Finset (Fin (M + 1))).Nonempty := Finset.univ_nonempty
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne δ
  refine ⟨Finset.univ.inf' hne δ, ?_, fun a ha => ?_⟩
  · rw [hi₀]; exact hδ_pos i₀
  · have ha_mem : a ∈ (s : Set (Fin (M + 1))).pi t := fun i _ =>
      hδ_sub i (Metric.mem_ball.2 ((ha i).trans_le (Finset.inf'_le δ (Finset.mem_univ i))))
    exact hsub ha_mem

private lemma pick_dense_approx {A : Set S2} {u₀ : S2} {r : ℝ}
    (hdense : Metric.ball u₀ r ⊆ closure A) {M : ℕ} {aStar : Fin (M + 1) → V3}
    (hnorm : ∀ i, ‖aStar i‖ = 1) (hdist : ∀ i, dist (aStar i) e3 < r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b : Fin (M + 1) → S2, (∀ i, b i ∈ A) ∧
      ∀ i, dist (householder (u₀ : V3) (b i : V3)) (aStar i) < ε := by
  have hpick : ∀ i : Fin (M + 1),
      ∃ b : S2, b ∈ A ∧ dist (householder (u₀ : V3) (b : V3)) (aStar i) < ε := by
    intro i
    let targetV : V3 := householder (u₀ : V3) (aStar i)
    have htarget_norm : ‖targetV‖ = 1 := by
      rw [householder_norm (sphere_norm_one u₀), hnorm i]
    let target : S2 := ⟨targetV, by simp [S2, htarget_norm]⟩
    have htarget_ball : target ∈ Metric.ball u₀ r := by
      rw [Metric.mem_ball, Subtype.dist_eq]
      change dist (householder (u₀ : V3) (aStar i)) (u₀ : V3) < r
      calc dist (householder (u₀ : V3) (aStar i)) (u₀ : V3)
          = dist (householder (u₀ : V3) (aStar i)) (householder (u₀ : V3) e3) := by
            rw [householder_e3 (sphere_norm_one u₀)]
        _ = dist (aStar i) e3 := householder_dist (sphere_norm_one u₀) _ _
        _ < r := hdist i
    obtain ⟨b, hbA, hbdist⟩ := Metric.mem_closure_iff.1 (hdense htarget_ball) ε hε
    refine ⟨b, hbA, ?_⟩
    rw [Subtype.dist_eq] at hbdist
    have hEq : dist (householder (u₀ : V3) (b : V3)) (aStar i) = dist (b : V3) targetV := by
      calc dist (householder (u₀ : V3) (b : V3)) (aStar i)
          = dist (householder (u₀ : V3) (b : V3)) (householder (u₀ : V3) targetV) := by
            simp only [targetV, householder_invol]
        _ = dist (b : V3) targetV := householder_dist (sphere_norm_one u₀) _ _
    rw [hEq, dist_comm]
    exact hbdist
  choose b hbA hbdist using hpick
  exact ⟨b, hbA, hbdist⟩

private lemma exists_cycle_params {r : ℝ} (hr : 0 < r) :
    ∃ (r' s c : ℝ) (n : ℕ), 0 < r' ∧ r' ≤ r ∧ r' ≤ 1 / 2 ∧ s = r' / 4 ∧ 0 < c ∧
      s ^ 2 + c ^ 2 = 1 ∧ 1 ≤ n ∧ 2 * c ^ 2 < ((4 * n - 1 : ℕ) : ℝ) * s ^ 2 := by
  let r' : ℝ := min r (1 / 2)
  have hr' : 0 < r' := lt_min hr (by norm_num)
  have hr'_le_r : r' ≤ r := min_le_left _ _
  have hr'_le_half : r' ≤ 1 / 2 := min_le_right _ _
  let s : ℝ := r' / 4
  have hs_pos : 0 < s := by positivity
  have hs_lt : s < 1 / 4 := by dsimp only [s]; linarith only [hr'_le_half]
  let c : ℝ := Real.sqrt (1 - s ^ 2)
  have h1 : 0 < 1 - s ^ 2 := by nlinarith only [hs_pos, hs_lt]
  have hsc : s ^ 2 + c ^ 2 = 1 := by
    simp only [c, Real.sq_sqrt h1.le]; ring
  have hc_pos : 0 < c := Real.sqrt_pos.2 h1
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 * c ^ 2 / s ^ 2)
  refine ⟨r', s, c, n₀ + 1, hr', hr'_le_r, hr'_le_half, rfl, hc_pos, hsc, by omega, ?_⟩
  have hlt1 : (n₀ : ℝ) < ((4 * (n₀ + 1) - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n₀ < 4 * (n₀ + 1) - 1)
  have hlt2 : 2 * c ^ 2 / s ^ 2 < ((4 * (n₀ + 1) - 1 : ℕ) : ℝ) := hn₀.trans hlt1
  rwa [div_lt_iff₀ (pow_pos hs_pos 2)] at hlt2

private lemma exists_approx_signs {A : Set S2} {u₀ : S2} {r r' : ℝ}
    (hr' : 0 < r') (hr'_le_half : r' ≤ 1 / 2)
    (hdense : Metric.ball u₀ r ⊆ closure A) {M : ℕ} {aStar : Fin (M + 1) → V3}
    (hnorm : ∀ i, ‖aStar i‖ = 1) (hdist_r : ∀ i, dist (aStar i) e3 < r)
    (hdist_half : ∀ i, dist (aStar i) e3 < r' / 2)
    (hG0_pos : 0 < Gmap M aStar 0) (hG1_neg : Gmap M aStar 1 < 0) :
    ∃ (b : Fin (M + 1) → S2) (a : Fin (M + 1) → V3),
      (∀ i, b i ∈ A) ∧
      (∀ i, a i = householder (u₀ : V3) (b i : V3)) ∧
      (∀ i, dist (a i) e3 < 1 / 2) ∧
      0 < Gmap M a 0 ∧ Gmap M a 1 < 0 := by
  have hG0_cont : Continuous (fun a : Fin (M + 1) → V3 => Gmap M a 0) :=
    (continuous_Gmap M).comp (continuous_id.prodMk continuous_const)
  have hG1_cont : Continuous (fun a : Fin (M + 1) → V3 => -Gmap M a 1) :=
    ((continuous_Gmap M).comp (continuous_id.prodMk continuous_const)).neg
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := exists_ball_pos_of_continuous hG0_cont hG0_pos
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := exists_ball_pos_of_continuous hG1_cont (neg_pos.2 hG1_neg)
  obtain ⟨ε, hε_pos, hε_le0, hε_le1, hε_ler⟩ :
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ ε ≤ ε₁ ∧ ε ≤ r' / 2 :=
    ⟨min (min ε₀ ε₁) (r' / 2), lt_min (lt_min hε₀_pos hε₁_pos) (by linarith only [hr']),
      (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  obtain ⟨b, hbA, hbdist⟩ := pick_dense_approx hdense hnorm hdist_r hε_pos
  refine ⟨b, fun i => householder (u₀ : V3) (b i : V3), hbA, fun _ => rfl, ?_, ?_, ?_⟩
  · intro i
    have h1 := (hbdist i).trans_le hε_ler
    have h2 := hdist_half i
    have htri := dist_triangle (householder (u₀ : V3) (b i : V3)) (aStar i) e3
    linarith only [h1, h2, htri, hr'_le_half]
  · exact hε₀ _ (fun i => (hbdist i).trans_le hε_le0)
  · exact neg_pos.1 (hε₁ _ (fun i => (hbdist i).trans_le hε_le1))

private lemma exists_root_Gmap {M : ℕ} {a : Fin (M + 1) → V3}
    (h0 : 0 < Gmap M a 0) (h1 : Gmap M a 1 < 0) :
    ∃ tStar : ℝ, Gmap M a tStar = 0 := by
  have hGt_cont : Continuous (fun t : ℝ => Gmap M a t) :=
    (continuous_Gmap M).comp (continuous_const.prodMk continuous_id)
  have hmem0 : (0 : ℝ) ∈ Set.Icc (Gmap M a 1) (Gmap M a 0) := ⟨h1.le, h0.le⟩
  obtain ⟨tStar, _, htStar⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
    hGt_cont.continuousOn hmem0
  exact ⟨tStar, htStar⟩

private lemma exists_odd_cycle_in_neighborhood {A : Set S2} {u₀ : S2} {r : ℝ} (hr : 0 < r)
    (hdense : Metric.ball u₀ r ⊆ closure A) :
    ∃ (N : ℕ) (v : Fin (2 * N + 1) → S2),
      (∀ i, ∃ a ∈ A, orthoGraph.Adj (v i) a) ∧
      (∀ i : Fin (2 * N), orthoGraph.Adj (v i.castSucc) (v i.succ)) ∧
      orthoGraph.Adj (v ⟨2 * N, by omega⟩) (v 0) := by
  obtain ⟨r', s, c, n, hr', hr'_le_r, hr'_le_half, hs, hc_pos, hsc, hn, hcond⟩ :=
    exists_cycle_params hr
  have hdist_half : ∀ i : Fin (2 * (2 * n) + 1), dist (idealA (2 * (2 * n)) s c i) e3 < r' / 2 :=
    idealA_dist hr' hs hc_pos hsc
  have hdist_r : ∀ i : Fin (2 * (2 * n) + 1), dist (idealA (2 * (2 * n)) s c i) e3 < r := fun i =>
    by linarith only [hdist_half i, hr'_le_r, hr']
  obtain ⟨b, a, hbA, ha_eq, ha_ball, hGa0, hGa1⟩ :=
    exists_approx_signs hr' hr'_le_half hdense (idealA_norm hsc) hdist_r hdist_half
      (G_idealA_zero hn hc_pos) (G_idealA_one hn hc_pos hcond)
  obtain ⟨tStar, htStar⟩ := exists_root_Gmap hGa0 hGa1
  obtain ⟨v, hv1, hv2, hv3⟩ := odd_cycle_of_zero hbA ha_eq ha_ball htStar
  exact ⟨2 * n, v, hv1, hv2, hv3⟩

private lemma no_odd_cycle_two_colorable {N : ℕ} {v : Fin (2 * N + 1) → S2}
    {col : S2 → Bool}
    (hstep : ∀ i : Fin (2 * N), col (v i.castSucc) ≠ col (v i.succ))
    (hclose : col (v ⟨2 * N, by omega⟩) ≠ col (v 0)) : False := by
  have hparity : ∀ (j : ℕ) (hj : j ≤ 2 * N),
      col (v ⟨j, by omega⟩) = if j % 2 = 0 then col (v 0) else !(col (v 0)) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hne := hstep ⟨j, by omega⟩
      change col (v ⟨j, by omega⟩) ≠ col (v ⟨j + 1, by omega⟩) at hne
      rw [hprev] at hne
      cases hc0 : col (v 0) <;> cases hcj : col (v ⟨j + 1, by omega⟩) <;>
        by_cases hp : j % 2 = 0 <;> simp [hc0, hcj, hp] at hne ⊢ <;> omega
  have hlast := hparity (2 * N) le_rfl
  simp only [Nat.mul_mod_right, ↓reduceIte] at hlast
  exact hclose hlast

end OMA_opg_circular_colouring_Proof

open OMA_opg_circular_colouring_Proof in
theorem OMA.solution : type_of% @OMA.S_opg_circular_colouring_the_orthogonality_graph.main := by
  set S : Set ℝ := {r : ℝ | ∃ p q : ℕ, 1 ≤ q ∧ 1 ≤ p ∧ r = (p : ℝ) / q ∧
    ∃ c : S2 → Fin p, IsCircularColoring orthoGraph p q c}
  have h4_mem : (4 : ℝ) ∈ S :=
    ⟨4, 1, le_rfl, by omega, by norm_num, color4, color4_isCircularColoring⟩
  have hge4 : ∀ r ∈ S, (4 : ℝ) ≤ r := by
    rintro r ⟨p, q, hq, hp, rfl, c, hc⟩
    by_contra hlt
    push Not at hlt
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hpq_real : (p : ℝ) < 4 * (q : ℝ) := (div_lt_iff₀ hq_pos).1 hlt
    have hpq : p < 4 * q := by exact_mod_cast hpq_real
    have : Nonempty S2 := ⟨⟨e3, by simp [S2, norm_e3]⟩⟩
    obtain ⟨i₀, u₀, r₀, hr₀, hdense⟩ := exists_ball_subset_closure c
    obtain ⟨col, hcol⟩ := neighborhood_two_colorable hq hp hpq hc i₀
    obtain ⟨N, v, hv_nbhd, hv_step, hv_close⟩ := exists_odd_cycle_in_neighborhood hr₀ hdense
    exact no_odd_cycle_two_colorable
      (fun i => hcol _ _ (hv_nbhd i.castSucc) (hv_nbhd i.succ) (hv_step i))
      (hcol _ _ (hv_nbhd ⟨2 * N, by omega⟩) (hv_nbhd 0) hv_close)
  change sInf S = 4
  exact le_antisymm (csInf_le ⟨4, fun r hr => hge4 r hr⟩ h4_mem)
    (le_csInf ⟨4, h4_mem⟩ fun r hr => hge4 r hr)
