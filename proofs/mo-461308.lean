import OMAStatements.S_mo_461308

open scoped RealInnerProductSpace NNReal
open Set Metric InnerProductSpace Submodule

namespace OMA.Mo461308

private abbrev E (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

private def basisVec {n : ℕ} (i : Fin n) : E n :=
  WithLp.toLp 2 (Pi.single i (1 : ℝ))

private def gen {n : ℕ} (p : Fin n × Bool) : E n :=
  if p.2 then basisVec p.1 else -basisVec p.1

private lemma inner_basisVec {n : ℕ} (x : E n) (i : Fin n) :
    ⟪x, basisVec i⟫_ℝ = x i := by
  classical
  simp [PiLp.inner_apply, basisVec]

private lemma inner_gen_le_zero {n : ℕ} {M : Fin n → ℝ} {x y : E n}
    (hx : ∀ i, |x i| ≤ M i) (p : Fin n × Bool)
    (hp : if p.2 then y p.1 = M p.1 else y p.1 = -M p.1) :
    ⟪x - y, gen p⟫_ℝ ≤ 0 := by
  rcases p with ⟨i, b⟩
  have hxi := abs_le.mp (hx i)
  cases b <;> simp only [gen, ↓reduceIte, Bool.false_eq_true] at hp ⊢
  · rw [inner_neg_right, inner_basisVec, PiLp.sub_apply]
    linarith [hxi.1]
  · rw [inner_basisVec, PiLp.sub_apply]
    linarith [hxi.2]

private def coneGen {n : ℕ} (V : Submodule ℝ (E n)) (A : Finset (Fin n × Bool)) : Set (E n) :=
  { z | ∃ u ∈ Vᗮ, ∃ c : A → ℝ, (∀ j, 0 ≤ c j) ∧ z = u + ∑ j : A, c j • gen j.1 }

private lemma zero_mem_coneGen {n : ℕ} (V : Submodule ℝ (E n)) (A : Finset (Fin n × Bool)) :
    (0 : E n) ∈ coneGen V A :=
  ⟨0, Vᗮ.zero_mem, fun _ => 0, fun _ => le_rfl, by simp⟩

private lemma convex_coneGen {n : ℕ} (V : Submodule ℝ (E n)) (A : Finset (Fin n × Bool)) :
    Convex ℝ (coneGen V A) := by
  rintro z₁ ⟨u₁, hu₁, c₁, hc₁, rfl⟩ z₂ ⟨u₂, hu₂, c₂, hc₂, rfl⟩ a b ha hb _
  refine ⟨a • u₁ + b • u₂, Vᗮ.add_mem (Vᗮ.smul_mem a hu₁) (Vᗮ.smul_mem b hu₂),
    fun j => a * c₁ j + b * c₂ j, fun j => add_nonneg (mul_nonneg ha (hc₁ j)) (mul_nonneg hb (hc₂ j)), ?_⟩
  simp only [smul_add, Finset.smul_sum, smul_smul, add_smul, Finset.sum_add_distrib]
  abel

private lemma orth_mem_coneGen {n : ℕ} (V : Submodule ℝ (E n)) (A : Finset (Fin n × Bool))
    {w : E n} (hw : w ∈ Vᗮ) : w ∈ coneGen V A :=
  ⟨w, hw, fun _ => 0, fun _ => le_rfl, by simp⟩

private lemma gen_mem_coneGen {n : ℕ} (V : Submodule ℝ (E n)) (A : Finset (Fin n × Bool))
    {p : Fin n × Bool} (hp : p ∈ A) : gen p ∈ coneGen V A := by
  classical
  refine ⟨0, Vᗮ.zero_mem, fun j => if j.1 = p then 1 else 0,
    fun j => by dsimp only; split_ifs <;> norm_num, ?_⟩
  simp only [zero_add]
  have hp' : (⟨p, hp⟩ : A) ∈ (Finset.univ : Finset A) := Finset.mem_univ _
  rw [Finset.sum_eq_single ⟨p, hp⟩]
  · simp
  · intro j _ hj
    have hne : j.1 ≠ p := fun h => hj (Subtype.ext h)
    simp [hne]
  · intro hmem; exact absurd hp' hmem

private noncomputable def coneMap {n : ℕ} (V : Submodule ℝ (E n)) (S : Finset (Fin n × Bool)) :
    (Vᗮ × (S → ℝ)) →ₗ[ℝ] E n where
  toFun uc := (uc.1 : E n) + ∑ j : S, uc.2 j • gen j.1
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply, add_smul,
      Finset.sum_add_distrib]
    abel
  map_smul' r x := by
    simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, Pi.smul_apply, smul_add,
      Finset.smul_sum, smul_smul, smul_eq_mul, RingHom.id_apply]

private lemma coneMap_injective {n : ℕ} (V : Submodule ℝ (E n)) (S : Finset (Fin n × Bool))
    [V.HasOrthogonalProjection]
    (hLI : LinearIndependent ℝ (fun j : S => V.orthogonalProjectionOnto (gen j.1))) :
    Function.Injective (coneMap V S) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨⟨u, hu⟩, c⟩ huc
  have hproj : V.orthogonalProjectionOnto (coneMap V S (⟨u, hu⟩, c)) = 0 := by
    rw [huc, map_zero]
  simp only [coneMap, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum, map_smul,
    V.orthogonalProjectionOnto_apply_of_mem_orthogonal hu, zero_add] at hproj
  have hc0 : c = 0 := funext (Fintype.linearIndependent_iff.mp hLI c hproj)
  subst hc0
  simp only [coneMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, zero_smul,
    Finset.sum_const_zero, add_zero] at huc
  ext <;> simp [huc]

private lemma coneGen_closed_of_LI {n : ℕ} (V : Submodule ℝ (E n)) (S : Finset (Fin n × Bool))
    [V.HasOrthogonalProjection]
    (hLI : LinearIndependent ℝ (fun j : S => V.orthogonalProjectionOnto (gen j.1))) :
    IsClosed (coneGen V S) := by
  have hinj := coneMap_injective V S hLI
  obtain ⟨K, _, hK⟩ := (coneMap V S).injective_iff_antilipschitz.mp hinj
  let fL : (Vᗮ × (S → ℝ)) →L[ℝ] E n :=
    ⟨coneMap V S, LinearMap.continuous_of_finiteDimensional (coneMap V S)⟩
  have hce : Topology.IsClosedEmbedding fL := hK.isClosedEmbedding fL.uniformContinuous
  let Q : Set (Vᗮ × (S → ℝ)) := { uc | ∀ j : S, 0 ≤ uc.2 j }
  have hQ_closed : IsClosed Q := by
    have : Q = ⋂ j : S, { uc : Vᗮ × (S → ℝ) | 0 ≤ uc.2 j } := by ext uc; simp [Q]
    rw [this]
    refine isClosed_iInter fun j => ?_
    exact isClosed_Ici.preimage ((continuous_apply j).comp continuous_snd)
  have himg : coneGen V S = (coneMap V S) '' Q := by
    ext z
    constructor
    · rintro ⟨u, hu, c, hc, rfl⟩
      exact ⟨(⟨u, hu⟩, c), hc, rfl⟩
    · rintro ⟨⟨⟨u, hu⟩, c⟩, hc, rfl⟩
      exact ⟨u, hu, c, hc, rfl⟩
  rw [himg]
  exact hce.isClosed_iff_image_isClosed.mp hQ_closed

private lemma coneGen_reduce {n : ℕ} (V : Submodule ℝ (E n)) [V.HasOrthogonalProjection]
    (A : Finset (Fin n × Bool)) {z : E n} (hz : z ∈ coneGen V A) :
    ∃ S ⊆ A, LinearIndependent ℝ (fun j : S => V.orthogonalProjectionOnto (gen j.1)) ∧
      z ∈ coneGen V S := by
  classical
  have hstrong : ∀ m : ℕ, ∀ S : Finset (Fin n × Bool), S.card ≤ m → S ⊆ A →
      z ∈ coneGen V S →
      ∃ S' ⊆ A, LinearIndependent ℝ (fun j : S' => V.orthogonalProjectionOnto (gen j.1)) ∧
        z ∈ coneGen V S' := by
    intro m
    induction m with
    | zero =>
      intro S hcard hSA hzS
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      subst hS0
      refine ⟨∅, Finset.empty_subset _, ?_, hzS⟩
      exact linearIndependent_empty_type
    | succ m ih =>
      intro S hcard hSA hzS
      obtain ⟨u, hu, c, hc, rfl⟩ := hzS
      by_cases hzero : ∃ j : S, c j = 0
      · obtain ⟨⟨j₀, hj₀⟩, hcj0⟩ := hzero
        have hcard' : (S.erase j₀).card ≤ m := by
          rw [Finset.card_erase_of_mem hj₀]
          omega
        refine ih (S.erase j₀) hcard' (Finset.Subset.trans (Finset.erase_subset _ _) hSA) ?_
        refine ⟨u, hu, fun j => c ⟨j.1, Finset.mem_of_mem_erase j.2⟩,
          fun j => hc _, ?_⟩
        congr 1
        let f : S → E n := fun j => c j • gen j.1
        have hs1 : ∑ j : S, c j • gen j.1 = ∑ p ∈ S, if hp : p ∈ S then c ⟨p, hp⟩ • gen p else 0 := by
          rw [← Finset.sum_coe_sort S]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [j.2]
        have hs2 : ∑ j : ↑(S.erase j₀), c ⟨j.1, Finset.mem_of_mem_erase j.2⟩ • gen j.1 =
            ∑ p ∈ S.erase j₀, if hp : p ∈ S then c ⟨p, hp⟩ • gen p else 0 := by
          rw [← Finset.sum_coe_sort (S.erase j₀)]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [Finset.mem_of_mem_erase j.2]
        rw [hs1, hs2, ← Finset.add_sum_erase S _ hj₀]
        simp [hj₀, hcj0]
      · push Not at hzero
        have hcpos : ∀ j : S, 0 < c j := fun j => lt_of_le_of_ne (hc j) (Ne.symm (hzero j))
        by_cases hLI : LinearIndependent ℝ (fun j : S => V.orthogonalProjectionOnto (gen j.1))
        · exact ⟨S, hSA, hLI, ⟨u, hu, c, hc, rfl⟩⟩
        · rw [Fintype.linearIndependent_iff] at hLI
          push Not at hLI
          obtain ⟨a, ha_sum, j₀, hj₀_ne⟩ := hLI
          have ha_pos : ∃ a' : S → ℝ, (∑ j : S, a' j • V.orthogonalProjectionOnto (gen j.1) = 0) ∧
              ∃ j₁ : S, 0 < a' j₁ := by
            rcases lt_or_gt_of_ne hj₀_ne with hlt | hgt
            · refine ⟨-a, ?_, j₀, neg_pos.mpr hlt⟩
              simpa [Pi.neg_apply, neg_smul] using congrArg Neg.neg ha_sum
            · exact ⟨a, ha_sum, j₀, hgt⟩
          clear a ha_sum j₀ hj₀_ne
          obtain ⟨a, ha_sum, j₁, hj₁_pos⟩ := ha_pos
          let pos : Finset S := Finset.univ.filter (fun j : S => 0 < a j)
          have hpos : pos.Nonempty := ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁_pos⟩⟩
          let t : ℝ := pos.inf' hpos (fun j => c j / a j)
          obtain ⟨jmin, hjmin_mem, hjmin_eq⟩ := Finset.exists_mem_eq_inf' hpos (fun j => c j / a j)
          have ht_le : ∀ j ∈ pos, t ≤ c j / a j := fun j hj => Finset.inf'_le _ hj
          have hajmin_pos : 0 < a jmin := (Finset.mem_filter.mp hjmin_mem).2
          have ht_pos : 0 < t := by
            dsimp only [t]
            rw [hjmin_eq]
            exact div_pos (hcpos jmin) hajmin_pos
          have hcjmin : c jmin - t * a jmin = 0 := by
            dsimp only [t]
            rw [hjmin_eq, div_mul_cancel₀ _ (ne_of_gt hajmin_pos), sub_self]
          let w : E n := ∑ j : S, a j • gen j.1
          have hw_orth : w ∈ Vᗮ := by
            rw [← V.orthogonalProjectionOnto_eq_zero_iff]
            simp only [w, map_sum, map_smul, ha_sum]
          have hcard' : (S.erase jmin.1).card ≤ m := by
            rw [Finset.card_erase_of_mem jmin.2]
            omega
          refine ih (S.erase jmin.1) hcard'
            (Finset.Subset.trans (Finset.erase_subset _ _) hSA) ?_
          refine ⟨u + t • w, Vᗮ.add_mem hu (Vᗮ.smul_mem t hw_orth),
            fun j => c ⟨j.1, Finset.mem_of_mem_erase j.2⟩ - t * a ⟨j.1, Finset.mem_of_mem_erase j.2⟩,
            fun j => ?_, ?_⟩
          · let j' : S := ⟨j.1, Finset.mem_of_mem_erase j.2⟩
            by_cases haj : 0 < a j'
            · have hjpos : j' ∈ pos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, haj⟩
              have hle := ht_le j' hjpos
              rw [le_div_iff₀ haj] at hle
              linarith
            · push Not at haj
              have hta : t * a j' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) haj
              linarith [hc j']
          · have hw_eq : u + ∑ j : S, c j • gen j.1 =
                (u + t • w) + ∑ j : S, (c j - t * a j) • gen j.1 := by
              simp only [w, Finset.smul_sum, smul_smul, sub_smul, Finset.sum_sub_distrib]
              abel
            rw [hw_eq]
            congr 1
            have hs1 : ∑ j : S, (c j - t * a j) • gen j.1 =
                ∑ p ∈ S, if hp : p ∈ S then (c ⟨p, hp⟩ - t * a ⟨p, hp⟩) • gen p else 0 := by
              rw [← Finset.sum_coe_sort S]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp [j.2]
            have hs2 : ∑ j : ↑(S.erase jmin.1),
                (c ⟨j.1, Finset.mem_of_mem_erase j.2⟩ - t * a ⟨j.1, Finset.mem_of_mem_erase j.2⟩) •
                  gen j.1 =
                ∑ p ∈ S.erase jmin.1,
                  if hp : p ∈ S then (c ⟨p, hp⟩ - t * a ⟨p, hp⟩) • gen p else 0 := by
              rw [← Finset.sum_coe_sort (S.erase jmin.1)]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp [Finset.mem_of_mem_erase j.2]
            rw [hs1, hs2, ← Finset.add_sum_erase S _ jmin.2]
            simp [jmin.2, hcjmin]
  exact hstrong A.card A le_rfl (Finset.Subset.refl _) hz

private lemma coneGen_closed {n : ℕ} (V : Submodule ℝ (E n)) [V.HasOrthogonalProjection]
    (A : Finset (Fin n × Bool)) :
    IsClosed (coneGen V A) := by
  classical
  let good : Finset (Finset (Fin n × Bool)) :=
    A.powerset.filter (fun S => LinearIndependent ℝ (fun j : S => V.orthogonalProjectionOnto (gen j.1)))
  have hEq : coneGen V A = ⋃ S ∈ good, coneGen V S := by
    ext z
    constructor
    · intro hz
      obtain ⟨S, hSA, hLI, hzS⟩ := coneGen_reduce V A hz
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSA, hLI⟩) hzS
    · intro hz
      rw [Set.mem_iUnion₂] at hz
      obtain ⟨S, hSgood, u, hu, c, hc, rfl⟩ := hz
      have hSA : S ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hSgood).1
      refine ⟨u, hu, fun j => if hj : j.1 ∈ S then c ⟨j.1, hj⟩ else 0, fun j => by
        dsimp only
        split_ifs with hj
        · exact hc _
        · exact le_rfl, ?_⟩
      congr 1
      have hs1 : ∑ j : S, c j • gen j.1 =
          ∑ p ∈ S, if hp : p ∈ S then c ⟨p, hp⟩ • gen p else 0 := by
        rw [← Finset.sum_coe_sort S]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [j.2]
      have hs2 : ∑ j : A, (if hj : j.1 ∈ S then c ⟨j.1, hj⟩ else 0) • gen j.1 =
          ∑ p ∈ A, if hp : p ∈ S then c ⟨p, hp⟩ • gen p else 0 := by
        rw [← Finset.sum_coe_sort A]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j.1 ∈ S <;> simp [hj]
      rw [hs1, hs2]
      exact Finset.sum_subset hSA fun p _ hpS => by simp [hpS]
  rw [hEq]
  refine good.finite_toSet.isClosed_biUnion fun S hSgood => ?_
  exact coneGen_closed_of_LI V S (Finset.mem_filter.mp hSgood).2

private lemma sub_mem_coneGen {n : ℕ} (M : Fin n → ℝ)
    (L : AffineSubspace ℝ (E n)) [L.direction.HasOrthogonalProjection]
    {x y : E n} (_hx : x ∈ OMA.S_mo_461308.rectangle M)
    (hyR : y ∈ OMA.S_mo_461308.rectangle M) (hyL : y ∈ L)
    (hmin : ∀ z ∈ OMA.S_mo_461308.rectangle M, z ∈ L → dist x y ≤ dist x z) :
    x - y ∈ coneGen L.direction
      (Finset.univ.filter (fun p : Fin n × Bool => if p.2 then y p.1 = M p.1 else y p.1 = -M p.1)) := by
  classical
  let A : Finset (Fin n × Bool) :=
    Finset.univ.filter (fun p : Fin n × Bool => if p.2 then y p.1 = M p.1 else y p.1 = -M p.1)
  let K : Set (E n) := coneGen L.direction A
  have hK_closed : IsClosed K := coneGen_closed L.direction A
  have hK_ne : K.Nonempty := ⟨0, zero_mem_coneGen _ _⟩
  have hK_conv : Convex ℝ K := convex_coneGen _ _
  obtain ⟨q, hqK, hq_min⟩ :=
    exists_norm_eq_iInf_of_complete_convex hK_ne hK_closed.isComplete hK_conv (x - y)
  let h : E n := (x - y) - q
  by_cases hh : h = 0
  · have : x - y = q := sub_eq_zero.mp hh
    rwa [this]
  · exfalso
    have hvar : ∀ r ∈ K, ⟪h, r - q⟫_ℝ ≤ 0 :=
      (norm_eq_iInf_iff_real_inner_le_zero hK_conv hqK).mp hq_min
    have h0 := hvar 0 (zero_mem_coneGen _ _)
    have h2 : (2 : ℝ) • q ∈ K := by
      rcases hqK with ⟨u, hu, c, hc, rfl⟩
      refine ⟨(2 : ℝ) • u, L.directionᗮ.smul_mem 2 hu, fun j => 2 * c j,
        fun j => mul_nonneg zero_le_two (hc j), ?_⟩
      simp only [smul_add, Finset.smul_sum, smul_smul]
    have h2' := hvar ((2 : ℝ) • q) h2
    have hq_inner : ⟪h, q⟫_ℝ = 0 := by
      have h0' : -⟪h, q⟫_ℝ ≤ 0 := by simpa [sub_eq_add_neg] using h0
      have h2'' : ⟪h, q⟫_ℝ ≤ 0 := by
        have : (2 : ℝ) • q - q = q := by module
        simpa [this] using h2'
      linarith
    have hcone : ∀ r ∈ K, ⟪h, r⟫_ℝ ≤ 0 := fun r hr => by
      have hr' := hvar r hr
      rw [inner_sub_right, hq_inner, sub_zero] at hr'
      exact hr'
    have hh_dir : h ∈ L.direction := by
      rw [← L.direction.orthogonal_orthogonal]
      intro w hw
      have hw1 : ⟪h, w⟫_ℝ ≤ 0 := hcone w (orth_mem_coneGen _ _ hw)
      have hw2 : ⟪h, -w⟫_ℝ ≤ 0 := hcone (-w) (orth_mem_coneGen _ _ (L.directionᗮ.neg_mem hw))
      rw [inner_neg_right] at hw2
      rw [real_inner_comm]
      linarith
    have hh_face : ∀ i : Fin n,
        (y i = M i → h i ≤ 0) ∧ (y i = -M i → 0 ≤ h i) := fun i => by
      constructor
      · intro hi
        have hp : (i, true) ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hi]⟩
        have hle := hcone (gen (i, true)) (gen_mem_coneGen _ _ hp)
        simpa [gen, inner_basisVec] using hle
      · intro hi
        have hp : (i, false) ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hi]⟩
        have hle := hcone (gen (i, false)) (gen_mem_coneGen _ _ hp)
        simp only [gen, Bool.false_eq_true, ↓reduceIte, inner_neg_right, inner_basisVec] at hle
        linarith
    have hstep : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ y + t • h ∈ OMA.S_mo_461308.rectangle M := by
      have hcoord : ∀ i : Fin n, ∃ δ : ℝ, 0 < δ ∧
          ∀ t : ℝ, 0 < t → t ≤ δ → |y i + t * h i| ≤ M i := fun i => by
        have hyi := abs_le.mp (hyR i)
        have hMi : 0 ≤ M i := le_trans (abs_nonneg (y i)) (hyR i)
        by_cases hhi0 : h i = 0
        · refine ⟨1, zero_lt_one, fun t _ _ => ?_⟩
          simpa [hhi0] using hyR i
        · by_cases htop : y i = M i
          · have hhi_neg : h i < 0 := lt_of_le_of_ne ((hh_face i).1 htop) hhi0
            by_cases hbot : y i = -M i
            · exact absurd (le_antisymm ((hh_face i).1 htop) ((hh_face i).2 hbot)) hhi0
            · have hgt : -M i < y i := lt_of_le_of_ne hyi.1 (Ne.symm hbot)
              refine ⟨(y i + M i) / (-h i), div_pos (by linarith) (neg_pos.mpr hhi_neg),
                fun t ht0 htle => ?_⟩
              rw [abs_le]
              have hmul : t * (-h i) ≤ y i + M i := (le_div_iff₀ (neg_pos.mpr hhi_neg)).mp htle
              have hnonpos : t * h i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht0) (le_of_lt hhi_neg)
              constructor <;> linarith
          · by_cases hbot : y i = -M i
            · have hhi_pos : 0 < h i := lt_of_le_of_ne ((hh_face i).2 hbot) (Ne.symm hhi0)
              have hlt : y i < M i := lt_of_le_of_ne hyi.2 htop
              refine ⟨(M i - y i) / h i, div_pos (by linarith) hhi_pos, fun t ht0 htle => ?_⟩
              rw [abs_le]
              have hmul : t * h i ≤ M i - y i := (le_div_iff₀ hhi_pos).mp htle
              have hnonneg : 0 ≤ t * h i := mul_nonneg (le_of_lt ht0) (le_of_lt hhi_pos)
              constructor <;> linarith
            · have hlt : y i < M i := lt_of_le_of_ne hyi.2 htop
              have hgt : -M i < y i := lt_of_le_of_ne hyi.1 (Ne.symm hbot)
              have hgap : 0 < min (M i - y i) (y i + M i) := lt_min (by linarith) (by linarith)
              refine ⟨min (M i - y i) (y i + M i) / |h i|, div_pos hgap (abs_pos.mpr hhi0),
                fun t _ htle => ?_⟩
              have hmul : t * |h i| ≤ min (M i - y i) (y i + M i) :=
                (le_div_iff₀ (abs_pos.mpr hhi0)).mp htle
              have h1 : t * h i ≤ M i - y i := by
                have := le_trans (mul_le_mul_of_nonneg_left (le_abs_self (h i)) (by positivity))
                  (le_trans hmul (min_le_left _ _))
                exact this
              have h2'' : -(y i + M i) ≤ t * h i := by
                have := le_trans (mul_le_mul_of_nonneg_left (neg_le_abs (h i)) (by positivity))
                  (le_trans hmul (min_le_right _ _))
                linarith [neg_mul t (h i)]
              rw [abs_le]
              constructor <;> linarith
      choose δ hδ_pos hδ_le using hcoord
      by_cases hn0 : (Finset.univ : Finset (Fin n)).Nonempty
      · let t := min (Finset.univ.inf' hn0 δ) 1
        have ht_pos : 0 < t := lt_min ((Finset.lt_inf'_iff hn0).mpr fun i _ => hδ_pos i) zero_lt_one
        refine ⟨t, ht_pos, min_le_right _ _, fun i => ?_⟩
        simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
          hδ_le i t ht_pos (le_trans (min_le_left _ _) (Finset.inf'_le δ (Finset.mem_univ i)))
      · rw [Finset.not_nonempty_iff_eq_empty] at hn0
        refine ⟨1, zero_lt_one, le_rfl, fun i => ?_⟩
        exact absurd (Finset.mem_univ i) (by simp [hn0])
    obtain ⟨t, ht_pos, ht_le1, hytR⟩ := hstep
    have hytL : t • h +ᵥ y ∈ L := AffineSubspace.vadd_mem_of_mem_direction
      (L.direction.smul_mem t hh_dir) hyL
    have hytL' : y + t • h ∈ L := by simpa [vadd_eq_add, add_comm] using hytL
    have hdist : dist x y ≤ dist x (y + t • h) := hmin (y + t • h) hytR hytL'
    have hnorm : ‖x - y‖ ≤ ‖x - (y + t • h)‖ := by simpa [dist_eq_norm] using hdist
    have hsq : ‖x - y‖ ^ 2 ≤ ‖(x - y) - t • h‖ ^ 2 := by
      have heq : x - (y + t • h) = (x - y) - t • h := by abel
      rw [← heq]
      exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hnorm
    rw [norm_sub_sq_real (x - y) (t • h)] at hsq
    have hpos_h : 0 < ‖h‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh)
    have hqh : ⟪q, h⟫_ℝ = 0 := by rw [real_inner_comm]; exact hq_inner
    have hinner_xy : ⟪x - y, h⟫_ℝ = ‖h‖ ^ 2 := by
      have : x - y = q + h := by simp [h]
      rw [this, inner_add_left, hqh, zero_add, real_inner_self_eq_norm_sq]
    have hsmul : ⟪x - y, t • h⟫_ℝ = t * ‖h‖ ^ 2 := by
      rw [inner_smul_right, hinner_xy]
    have hnorm_smul : ‖t • h‖ ^ 2 = t ^ 2 * ‖h‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos), mul_pow]
    have ht2 : t ^ 2 ≤ t := by nlinarith
    nlinarith [hpos_h, ht2]

end OMA.Mo461308

theorem OMA.solution : type_of% @OMA.S_mo_461308.main := by
  intro n k _ _ M L _ _
  classical
  have : CompleteSpace L.direction :=
    L.direction.closed_of_finiteDimensional.isComplete.completeSpace_coe
  have : L.direction.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace L.direction
  let good : Finset (Finset (Fin n × Bool)) :=
    Finset.univ.filter (fun S =>
      LinearIndependent ℝ (fun j : S => L.direction.orthogonalProjectionOnto (OMA.Mo461308.gen j.1)))
  have hbound : ∀ S : Finset (Fin n × Bool), S ∈ good →
      ∃ C_S : ℝ, 0 ≤ C_S ∧ ∀ u ∈ L.directionᗮ, ∀ c : S → ℝ,
        ‖u‖ ≤ C_S * ‖u + ∑ j : S, c j • OMA.Mo461308.gen j.1‖ := by
    intro S hS
    have hLI := (Finset.mem_filter.mp hS).2
    have hinj := OMA.Mo461308.coneMap_injective L.direction S hLI
    obtain ⟨K_S, _, hK_S⟩ := (OMA.Mo461308.coneMap L.direction S).injective_iff_antilipschitz.mp hinj
    refine ⟨(K_S : ℝ), NNReal.coe_nonneg K_S, fun u hu c => ?_⟩
    have hnorm := ZeroHomClass.bound_of_antilipschitz (OMA.Mo461308.coneMap L.direction S) hK_S
      (⟨u, hu⟩, c)
    have hle : ‖u‖ ≤ ‖((⟨u, hu⟩, c) : L.directionᗮ × (S → ℝ))‖ := by
      exact le_trans le_rfl (le_max_left _ _)
    exact le_trans hle hnorm
  choose C_S hC_nonneg hC_bound using hbound
  let fC : Finset (Fin n × Bool) → ℝ := fun S => if hS : S ∈ good then C_S S hS else 0
  let C : ℝ := 1 + ∑ S ∈ good, fC S
  have hfC_nonneg : ∀ S ∈ good, 0 ≤ fC S := fun S hS => by
    simp only [fC, hS, ↓reduceDIte]
    exact hC_nonneg S hS
  have hC_pos : 0 < C := by
    have hsum : 0 ≤ ∑ S ∈ good, fC S := Finset.sum_nonneg hfC_nonneg
    linarith
  have hC_ge : ∀ S (hS : S ∈ good), C_S S hS ≤ C := fun S hS => by
    have hle : fC S ≤ ∑ T ∈ good, fC T := Finset.single_le_sum hfC_nonneg hS
    simp only [fC, hS, ↓reduceDIte] at hle
    linarith
  refine ⟨1 / C, div_pos zero_lt_one hC_pos, fun x hxR hxL y hyR hyL hymin p hpL hxp => ?_⟩
  let A : Finset (Fin n × Bool) :=
    Finset.univ.filter (fun p : Fin n × Bool => if p.2 then y p.1 = M p.1 else y p.1 = -M p.1)
  have hsub : x - y ∈ OMA.Mo461308.coneGen L.direction A :=
    OMA.Mo461308.sub_mem_coneGen M L hxR hyR hyL hymin
  obtain ⟨S, hSA, hLI, u, hu, c, hc, hxy_eq⟩ :=
    OMA.Mo461308.coneGen_reduce L.direction A hsub
  have hSgood : S ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLI⟩
  have hu_le : ‖u‖ ≤ C * ‖x - y‖ := by
    rw [hxy_eq]
    exact le_trans (hC_bound S hSgood u hu c)
      (mul_le_mul_of_nonneg_right (hC_ge S hSgood) (norm_nonneg _))
  have hv_le : ⟪x - y, ∑ j : S, c j • OMA.Mo461308.gen j.1⟫_ℝ ≤ 0 := by
    rw [inner_sum]
    refine Finset.sum_nonpos fun j _ => ?_
    rw [inner_smul_right]
    refine mul_nonpos_of_nonneg_of_nonpos (hc j) ?_
    exact OMA.Mo461308.inner_gen_le_zero hxR j.1 (Finset.mem_filter.mp (hSA j.2)).2
  have hyp_dir : y - p ∈ L.direction := AffineSubspace.vsub_mem_direction hyL hpL
  have hyp_u : ⟪y - p, u⟫_ℝ = 0 := hu (y - p) hyp_dir
  have hxy_sq : ‖x - y‖ ^ 2 ≤ ‖x - p‖ * (C * ‖x - y‖) := by
    calc ‖x - y‖ ^ 2 = ⟪x - y, x - y⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪x - y, u + ∑ j : S, c j • OMA.Mo461308.gen j.1⟫_ℝ := by nth_rw 2 [hxy_eq]
      _ = ⟪x - y, u⟫_ℝ + ⟪x - y, ∑ j : S, c j • OMA.Mo461308.gen j.1⟫_ℝ := inner_add_right _ _ _
      _ ≤ ⟪x - y, u⟫_ℝ := by linarith
      _ = ⟪(x - p) - (y - p), u⟫_ℝ := by
          have : x - y = (x - p) - (y - p) := by abel
          rw [this]
      _ = ⟪x - p, u⟫_ℝ - ⟪y - p, u⟫_ℝ := inner_sub_left _ _ _
      _ = ⟪x - p, u⟫_ℝ := by rw [hyp_u, sub_zero]
      _ ≤ ‖x - p‖ * ‖u‖ := real_inner_le_norm _ _
      _ ≤ ‖x - p‖ * (C * ‖x - y‖) := mul_le_mul_of_nonneg_left hu_le (norm_nonneg _)
  have hxy_ne : x - y ≠ 0 := fun h => hxL (sub_eq_zero.mp h ▸ hyL)
  have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr hxy_ne
  have hxp_ne : x - p ≠ 0 := fun h => hxL (sub_eq_zero.mp h ▸ hpL)
  have hxp_pos : 0 < ‖x - p‖ := norm_pos_iff.mpr hxp_ne
  have hdist_le : ‖x - y‖ ≤ C * ‖x - p‖ := by
    have : ‖x - y‖ * ‖x - y‖ ≤ (C * ‖x - p‖) * ‖x - y‖ := by
      calc ‖x - y‖ * ‖x - y‖ = ‖x - y‖ ^ 2 := (sq _).symm
        _ ≤ ‖x - p‖ * (C * ‖x - y‖) := hxy_sq
        _ = (C * ‖x - p‖) * ‖x - y‖ := by ring
    exact le_of_mul_le_mul_right this hxy_pos
  have hcos : Real.cos (InnerProductGeometry.angle (y - x) (p - x)) = ‖x - p‖ / ‖x - y‖ := by
    rw [InnerProductGeometry.cos_angle]
    have hinner_num : ⟪y - x, p - x⟫_ℝ = ‖x - p‖ ^ 2 := by
      have heq : y - x = (y - p) - (x - p) := by abel
      have hpeq : p - x = -(x - p) := by abel
      have hperp : ⟪y - p, x - p⟫_ℝ = 0 := hxp (y - p) hyp_dir
      rw [heq, hpeq, inner_neg_right, inner_sub_left, hperp, zero_sub, neg_neg,
        real_inner_self_eq_norm_sq]
    have hn1 : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
    have hn2 : ‖p - x‖ = ‖x - p‖ := norm_sub_rev p x
    rw [hinner_num, hn1, hn2, sq, mul_comm ‖x - y‖ ‖x - p‖,
      mul_div_mul_left _ _ (ne_of_gt hxp_pos)]
  rw [hcos, abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
    div_le_div_iff₀ hC_pos hxy_pos, one_mul]
  simpa [mul_comm] using hdist_le
