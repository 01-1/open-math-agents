import OMAStatements.S_mo_331651

open Filter Topology Set
open OMA.S_mo_331651

namespace OMA.S_mo_331651.Proof

open Classical

private abbrev Idx : Type := ℝ × ℕ
private abbrev H : Type := lp (fun _ : Idx => ℂ) 2
private abbrev X : Type := ℝ → ℕ

private lemma not_normalSpace_pi_nat : ¬ NormalSpace X := by
  intro hNorm
  let F₀ : Set X := {f | ∀ n : ℕ, n ≠ 0 → Set.Subsingleton {a : ℝ | f a = n}}
  let F₁ : Set X := {f | ∀ n : ℕ, n ≠ 1 → Set.Subsingleton {a : ℝ | f a = n}}
  have hF₀ : IsClosed F₀ := by
    rw [← isOpen_compl_iff]
    have hcomp : F₀ᶜ = ⋃ (n : ℕ) (_ : n ≠ 0) (a : ℝ) (b : ℝ) (_ : a ≠ b),
        {f : X | f a = n} ∩ {f : X | f b = n} := by
      ext f
      simp only [F₀, mem_compl_iff, mem_setOf_eq, not_forall, mem_iUnion, mem_inter_iff,
        Set.Subsingleton, exists_prop]
      constructor
      · rintro ⟨n, hn, a, ha, b, hb, hab⟩
        exact ⟨n, hn, a, b, hab, ha, hb⟩
      · rintro ⟨n, hn, a, b, hab, ha, hb⟩
        exact ⟨n, hn, a, ha, b, hb, hab⟩
    rw [hcomp]
    refine isOpen_iUnion fun n => isOpen_iUnion fun _ => isOpen_iUnion fun a =>
      isOpen_iUnion fun b => isOpen_iUnion fun _ => ?_
    exact ((isOpen_discrete ({n} : Set ℕ)).preimage
      (@continuous_apply ℝ (fun _ => ℕ) _ a)).inter
      ((isOpen_discrete ({n} : Set ℕ)).preimage
      (@continuous_apply ℝ (fun _ => ℕ) _ b))
  have hF₁ : IsClosed F₁ := by
    rw [← isOpen_compl_iff]
    have hcomp : F₁ᶜ = ⋃ (n : ℕ) (_ : n ≠ 1) (a : ℝ) (b : ℝ) (_ : a ≠ b),
        {f : X | f a = n} ∩ {f : X | f b = n} := by
      ext f
      simp only [F₁, mem_compl_iff, mem_setOf_eq, not_forall, mem_iUnion, mem_inter_iff,
        Set.Subsingleton, exists_prop]
      constructor
      · rintro ⟨n, hn, a, ha, b, hb, hab⟩
        exact ⟨n, hn, a, b, hab, ha, hb⟩
      · rintro ⟨n, hn, a, b, hab, ha, hb⟩
        exact ⟨n, hn, a, ha, b, hb, hab⟩
    rw [hcomp]
    refine isOpen_iUnion fun n => isOpen_iUnion fun _ => isOpen_iUnion fun a =>
      isOpen_iUnion fun b => isOpen_iUnion fun _ => ?_
    exact ((isOpen_discrete ({n} : Set ℕ)).preimage
      (@continuous_apply ℝ (fun _ => ℕ) _ a)).inter
      ((isOpen_discrete ({n} : Set ℕ)).preimage
      (@continuous_apply ℝ (fun _ => ℕ) _ b))
  have hdisj : Disjoint F₀ F₁ := by
    rw [Set.disjoint_left]
    intro f hf₀ hf₁
    have hinj : Function.Injective f := by
      intro a b hab
      by_cases h0 : f a = 0
      · exact hf₁ 0 (by decide) h0 (hab.symm.trans h0)
      · exact hf₀ (f a) h0 rfl hab.symm
    exact not_countable (α := ℝ) hinj.countable
  obtain ⟨U₀, U₁, hU₀_open, hU₁_open, hF₀U₀, hF₁U₁, hU_disj⟩ :=
    normal_separation hF₀ hF₁ hdisj
  let Good (D : Finset ℝ) (z : X) : Prop :=
    (∀ a ∉ D, z a = 0) ∧ (∀ a ∈ D, 2 ≤ z a) ∧ Set.InjOn z D
  have mem_F₀_of_good : ∀ {D z}, Good D z → z ∈ F₀ := by
    rintro D z ⟨h0, _, hinj⟩ n hn a ha b hb
    have haD : a ∈ D := by
      by_contra haD
      exact hn (ha.symm.trans (h0 a haD))
    have hbD : b ∈ D := by
      by_contra hbD
      exact hn (hb.symm.trans (h0 b hbD))
    exact hinj haD hbD (ha.trans hb.symm)
  have step : ∀ (D : Finset ℝ) (z : X), Good D z →
      ∃ (D' : Finset ℝ) (z' : X), Good D' z' ∧ D ⊆ D' ∧
        (∀ a ∈ D, z' a = z a) ∧
        ∀ w : X, (∀ a ∈ D', w a = z a) → w ∈ U₀ := by
    intro D z hgood
    have hzU₀ : z ∈ U₀ := hF₀U₀ (mem_F₀_of_good hgood)
    obtain ⟨E, hEU₀⟩ : ∃ E : Finset ℝ, {w : X | ∀ a ∈ E, w a = z a} ⊆ U₀ := by
      have := (isOpen_pi_iff.mp hU₀_open) z hzU₀
      rcases this with ⟨E, U, hU, hEU⟩
      refine ⟨E, fun w hw => hEU ?_⟩
      intro a ha
      rw [hw a ha]
      exact (hU a ha).2
    let D' := D ∪ E
    let M := 2 + D.sup z
    let L := (E \ D).toList
    let z' : X := fun a =>
      if a ∈ D then z a
      else if a ∈ D' then M + L.idxOf a
      else 0
    have hD' : D ⊆ D' := Finset.subset_union_left
    have h_eq : ∀ a ∈ D, z' a = z a := fun a ha => if_pos ha
    have h_good' : Good D' z' := by
      refine ⟨?_, ?_, ?_⟩
      · intro a ha
        have haD : a ∉ D := fun h => ha (hD' h)
        simp only [z', if_neg haD, if_neg ha]
      · intro a ha
        by_cases haD : a ∈ D
        · rw [h_eq a haD]; exact hgood.2.1 a haD
        · simp only [z', if_neg haD, if_pos ha]; omega
      · intro a ha b hb hab
        have ha' : a ∈ D' := ha
        have hb' : b ∈ D' := hb
        by_cases haD : a ∈ D <;> by_cases hbD : b ∈ D
        · simp only [z', if_pos haD, if_pos hbD] at hab
          exact hgood.2.2 haD hbD hab
        · simp only [z', if_pos haD, if_neg hbD, if_pos hb'] at hab
          have hle : z a ≤ D.sup z := Finset.le_sup haD
          omega
        · simp only [z', if_neg haD, if_pos ha', if_pos hbD] at hab
          have hle : z b ≤ D.sup z := Finset.le_sup hbD
          omega
        · simp only [z', if_neg haD, if_pos ha', if_neg hbD, if_pos hb'] at hab
          have hidx : L.idxOf a = L.idxOf b := by omega
          have haL : a ∈ L := Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨by
            rcases Finset.mem_union.mp ha' with h | h
            · exact (haD h).elim
            · exact h, haD⟩)
          have hbL : b ∈ L := Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨by
            rcases Finset.mem_union.mp hb' with h | h
            · exact (hbD h).elim
            · exact h, hbD⟩)
          have := congrArg (L[·]?) hidx
          rwa [List.getElem?_idxOf haL, List.getElem?_idxOf hbL, Option.some.injEq] at this
    refine ⟨D', z', h_good', hD', h_eq, fun w hw => hEU₀ fun a haE => ?_⟩
    exact hw a (Finset.mem_union_right D haE)
  let seq : ℕ → {p : Finset ℝ × X // Good p.1 p.2} :=
    Nat.rec ⟨⟨∅, fun _ => 0⟩, fun _ _ => rfl, fun _ h => by simp at h, fun _ h => by simp at h⟩
      fun _ prev =>
        let ex := step prev.1.1 prev.1.2 prev.2
        ⟨⟨ex.choose, ex.choose_spec.choose⟩, ex.choose_spec.choose_spec.1⟩
  let D : ℕ → Finset ℝ := fun n => (seq n).1.1
  let z : ℕ → X := fun n => (seq n).1.2
  have hstep_D : ∀ n, D n ⊆ D (n + 1) := fun n =>
    (step (seq n).1.1 (seq n).1.2 (seq n).2).choose_spec.choose_spec.2.1
  have hstep_eq : ∀ n, ∀ a ∈ D n, z (n + 1) a = z n a := fun n =>
    (step (seq n).1.1 (seq n).1.2 (seq n).2).choose_spec.choose_spec.2.2.1
  have hz_U₀ : ∀ n w, (∀ a ∈ D (n + 1), w a = z n a) → w ∈ U₀ := fun n =>
    (step (seq n).1.1 (seq n).1.2 (seq n).2).choose_spec.choose_spec.2.2.2
  have hD_le : ∀ {m n}, m ≤ n → D m ⊆ D n := by
    intro m n hmn
    induction hmn with
    | refl => exact Subset.rfl
    | step _ ih => exact ih.trans (hstep_D _)
  have hz_agree : ∀ {m n}, m ≤ n → ∀ a ∈ D m, z n a = z m a := by
    intro m n hmn
    induction hmn with
    | refl => intro _ _; rfl
    | step h ih =>
      intro a ha
      rw [hstep_eq _ a (hD_le h ha)]
      exact ih a ha
  let Dinf : Set ℝ := ⋃ n, (D n : Set ℝ)
  let g : X := fun a => if ha : a ∈ Dinf then z (Nat.find (mem_iUnion.mp ha)) a else 1
  have hg_eq : ∀ n a, a ∈ D n → g a = z n a := by
    intro n a ha
    have ha_inf : a ∈ Dinf := mem_iUnion.mpr ⟨n, ha⟩
    simp only [g, dif_pos ha_inf]
    set k := Nat.find (mem_iUnion.mp ha_inf)
    have hk : a ∈ D k := Nat.find_spec (mem_iUnion.mp ha_inf)
    rcases le_total k n with hkn | hnk
    · exact (hz_agree hkn a hk).symm
    · exact hz_agree hnk a ha
  have hg_F₁ : g ∈ F₁ := by
    intro m hm a ha b hb
    by_cases ha_inf : a ∈ Dinf
    · obtain ⟨n₁, hn₁⟩ := mem_iUnion.mp ha_inf
      have hge2 : 2 ≤ g a := by
        rw [hg_eq n₁ a hn₁]
        exact (seq n₁).2.2.1 a hn₁
      have hb_inf : b ∈ Dinf := by
        by_contra hb_inf
        have hb1 : g b = 1 := by simp [g, dif_neg hb_inf]
        have heq : g a = g b := ha.trans hb.symm
        omega
      obtain ⟨n₂, hn₂⟩ := mem_iUnion.mp hb_inf
      let N := max n₁ n₂
      have haN : a ∈ D N := hD_le (le_max_left n₁ n₂) hn₁
      have hbN : b ∈ D N := hD_le (le_max_right n₁ n₂) hn₂
      have hza : z N a = z N b := by
        rw [← hg_eq N a haN, ← hg_eq N b hbN, ha, hb]
      exact (seq N).2.2.2 haN hbN hza
    · have ha1 : g a = 1 := by simp [g, dif_neg ha_inf]
      exact (hm (ha.symm.trans ha1)).elim
  have hgU₁ : g ∈ U₁ := hF₁U₁ hg_F₁
  obtain ⟨E₁, hE₁U₁⟩ : ∃ E₁ : Finset ℝ, {w : X | ∀ a ∈ E₁, w a = g a} ⊆ U₁ := by
    have := (isOpen_pi_iff.mp hU₁_open) g hgU₁
    rcases this with ⟨E, U, hU, hEU⟩
    refine ⟨E, fun w hw => hEU ?_⟩
    intro a ha
    rw [hw a ha]
    exact (hU a ha).2
  have hE₁_bound : ∃ n : ℕ, ∀ a ∈ E₁, a ∈ Dinf → a ∈ D n := by
    have : ∀ a : ℝ, ∃ n : ℕ, a ∈ E₁ → a ∈ Dinf → a ∈ D n := by
      intro a
      by_cases ha : a ∈ Dinf
      · obtain ⟨n, hn⟩ := mem_iUnion.mp ha
        exact ⟨n, fun _ _ => hn⟩
      · exact ⟨0, fun _ h => (ha h).elim⟩
    choose fn hfn using this
    refine ⟨E₁.sup fn, fun a haE hainf => ?_⟩
    exact hD_le (Finset.le_sup haE) (hfn a haE hainf)
  obtain ⟨n, hn⟩ := hE₁_bound
  let h : X := fun a => if a ∈ D (n + 1) then z n a else g a
  have hhU₀ : h ∈ U₀ := hz_U₀ n h fun a ha => if_pos ha
  have hhU₁ : h ∈ U₁ := by
    refine hE₁U₁ fun a haE => ?_
    by_cases haD : a ∈ D (n + 1)
    · simp only [h, if_pos haD]
      have ha_inf : a ∈ Dinf := mem_iUnion.mpr ⟨n + 1, haD⟩
      exact (hg_eq n a (hn a haE ha_inf)).symm
    · simp only [h, if_neg haD]
  exact Set.disjoint_left.mp hU_disj hhU₀ hhU₁

private def swapPerm (f : X) : Equiv.Perm Idx where
  toFun := fun (a, k) =>
    if k = 0 then (a, f a + 1)
    else if k = f a + 1 then (a, 0)
    else (a, k)
  invFun := fun (a, k) =>
    if k = 0 then (a, f a + 1)
    else if k = f a + 1 then (a, 0)
    else (a, k)
  left_inv := fun (a, k) => by
    dsimp
    split_ifs with h1 h2 h3 <;> simp_all
  right_inv := fun (a, k) => by
    dsimp
    split_ifs with h1 h2 h3 <;> simp_all

private lemma swapPerm_symm (f : X) : (swapPerm f).symm = swapPerm f := rfl

private noncomputable def permUnit (σ : Equiv.Perm Idx) : H ≃ₗᵢ[ℂ] H :=
  { toFun := fun x => ⟨x ∘ σ.symm, by
      change Memℓp ((x : Idx → ℂ) ∘ σ.symm) 2
      rw [memℓp_gen_iff (by norm_num)]
      have hx := (memℓp_gen_iff (by norm_num)).mp (show Memℓp (x : Idx → ℂ) 2 from x.2)
      exact (σ.symm.summable_iff).mpr hx⟩
    invFun := fun x => ⟨x ∘ σ, by
      change Memℓp ((x : Idx → ℂ) ∘ σ) 2
      rw [memℓp_gen_iff (by norm_num)]
      have hx := (memℓp_gen_iff (by norm_num)).mp (show Memℓp (x : Idx → ℂ) 2 from x.2)
      exact (σ.summable_iff).mpr hx⟩
    left_inv := fun x => by ext i; simp
    right_inv := fun x => by ext i; simp
    map_add' := fun x y => by ext i; rfl
    map_smul' := fun c x => by ext i; rfl
    norm_map' := fun x => by
      have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
      rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
      congr 1
      exact σ.symm.tsum_eq (fun i => ‖x i‖ ^ (2 : ENNReal).toReal) }

private lemma permUnit_single (σ : Equiv.Perm Idx) (i : Idx) :
    permUnit σ (lp.single (E := fun _ : Idx => ℂ) 2 i (1 : ℂ)) =
      lp.single (E := fun _ : Idx => ℂ) 2 (σ i) (1 : ℂ) := by
  ext j
  change (lp.single (E := fun _ : Idx => ℂ) 2 i (1 : ℂ) : Idx → ℂ) (σ.symm j) =
    (lp.single (E := fun _ : Idx => ℂ) 2 (σ i) (1 : ℂ) : Idx → ℂ) j
  simp only [lp.coeFn_single, Pi.single_apply]
  by_cases hj : σ.symm j = i
  · have hj' : j = σ i := (Equiv.symm_apply_eq σ).mp hj
    simp [hj']
  · have hj' : j ≠ σ i := fun h => hj ((Equiv.symm_apply_eq σ).mpr h)
    simp [hj, hj']

private noncomputable def Φ (f : X) : H ≃ₗᵢ[ℂ] H := permUnit (swapPerm f)

private lemma dist_single_ge_one {i j : Idx} (hij : i ≠ j) :
    1 ≤ dist (lp.single (E := fun _ : Idx => ℂ) 2 i (1 : ℂ))
      (lp.single (E := fun _ : Idx => ℂ) 2 j (1 : ℂ)) := by
  rw [dist_eq_norm]
  have h1 : ‖(lp.single (E := fun _ : Idx => ℂ) 2 i (1 : ℂ) -
      lp.single (E := fun _ : Idx => ℂ) 2 j (1 : ℂ)) i‖ ≤
      ‖lp.single (E := fun _ : Idx => ℂ) 2 i (1 : ℂ) -
        lp.single (E := fun _ : Idx => ℂ) 2 j (1 : ℂ)‖ :=
    lp.norm_apply_le_norm (by norm_num) _ i
  have h2 : ‖(lp.single (E := fun _ : Idx => ℂ) 2 i (1 : ℂ) -
      lp.single (E := fun _ : Idx => ℂ) 2 j (1 : ℂ)) i‖ = 1 := by
    rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_single, lp.coeFn_single,
      Pi.single_eq_same, Pi.single_eq_of_ne hij, sub_zero, norm_one]
  exact h2.symm.trans_le h1

private lemma Φ_symm (f : X) : (Φ f).symm = Φ f := by
  ext x i
  change x (swapPerm f i) = x ((swapPerm f).symm i)
  rw [swapPerm_symm]

private lemma sum_single_apply (S : Finset Idx) (x : H) (j : Idx) :
    (∑ i ∈ S, lp.single (E := fun _ : Idx => ℂ) 2 i (x i)) j = if j ∈ S then x j else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S' hi ih =>
    rw [Finset.sum_insert hi, lp.coeFn_add, Pi.add_apply, ih, lp.coeFn_single, Pi.single_apply]
    by_cases hj : j = i
    · subst hj; simp [hi]
    · simp [hj]

theorem main_proof :
    ¬ ∀ (H' : Type) [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'],
      @ParacompactSpace (H' ≃ₗᵢ[ℂ] H')
        (TopologicalSpace.induced (fun U : H' ≃ₗᵢ[ℂ] H' => fun x : H' => U x) inferInstance) := by
  intro hAll
  let : TopologicalSpace (H ≃ₗᵢ[ℂ] H) :=
    TopologicalSpace.induced (fun U : H ≃ₗᵢ[ℂ] H => fun x : H => U x) inferInstance
  have : ParacompactSpace (H ≃ₗᵢ[ℂ] H) := hAll H
  have hΦ_cont : Continuous Φ := by
    rw [continuous_induced_rng, continuous_pi_iff]
    intro x
    rw [continuous_iff_continuousAt]
    intro f
    rw [Metric.continuousAt_iff']
    intro ε hε
    have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have hsum : HasSum (fun i : Idx => ‖x i‖ ^ (2 : ENNReal).toReal)
        (∑' i : Idx, ‖x i‖ ^ (2 : ENNReal).toReal) :=
      (lp.hasSum_norm hp x).summable.hasSum
    have hε2 : 0 < (ε / 2) ^ 2 := by positivity
    obtain ⟨S, hS⟩ : ∃ S : Finset Idx,
        (∑' i : Idx, ‖x i‖ ^ (2 : ENNReal).toReal) -
          ∑ i ∈ S, ‖x i‖ ^ (2 : ENNReal).toReal < (ε / 2) ^ 2 := by
      have := Metric.tendsto_atTop.mp hsum ((ε / 2) ^ 2) hε2
      obtain ⟨S, hS⟩ := this
      refine ⟨S, ?_⟩
      specialize hS S Subset.rfl
      rw [Real.dist_eq, abs_sub_comm] at hS
      exact lt_of_le_of_lt (le_abs_self _) hS
    let F : Finset ℝ := S.image Prod.fst
    refine mem_nhds_iff.mpr ⟨{g : X | ∀ a ∈ F, g a = f a}, fun g hg => ?_, ?_, fun a _ => rfl⟩
    · let y : H := ∑ i ∈ S, lp.single (E := fun _ : Idx => ℂ) 2 i (x i)
      have hy_eq : Φ g y = Φ f y := by
        simp only [y, map_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hiF : i.1 ∈ F := Finset.mem_image_of_mem _ hi
        have hsing : lp.single (E := fun _ : Idx => ℂ) 2 i (x i) =
            x i • lp.single (E := fun _ : Idx => ℂ) 2 i (1 : ℂ) := by
          ext j
          simp only [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_single, Pi.single_apply, smul_eq_mul]
          split_ifs <;> simp
        rw [hsing, map_smul, map_smul, Φ, Φ, permUnit_single, permUnit_single]
        congr 2
        rcases i with ⟨a, k⟩
        simp only [swapPerm, Equiv.coe_fn_mk, hg a hiF]
      have hdist_le : dist (Φ g x) (Φ f x) ≤ 2 * ‖x - y‖ := by
        rw [dist_eq_norm]
        calc ‖Φ g x - Φ f x‖
            = ‖Φ g (x - y) - Φ f (x - y)‖ := by
                rw [map_sub, map_sub, hy_eq, sub_sub_sub_cancel_right]
          _ ≤ ‖Φ g (x - y)‖ + ‖Φ f (x - y)‖ := norm_sub_le _ _
          _ = ‖x - y‖ + ‖x - y‖ := by rw [(Φ g).norm_map, (Φ f).norm_map]
          _ = 2 * ‖x - y‖ := by ring
      have hxy_norm : ‖x - y‖ < ε / 2 := by
        have hy_app : ∀ j : Idx, y j = if j ∈ S then x j else 0 :=
          sum_single_apply S x
        have hxy_app : ∀ j : Idx,
            ‖(x - y) j‖ ^ (2 : ENNReal).toReal + ‖y j‖ ^ (2 : ENNReal).toReal =
              ‖x j‖ ^ (2 : ENNReal).toReal := fun j => by
          rw [lp.coeFn_sub, Pi.sub_apply, hy_app j]
          split_ifs <;> simp
        have hsum_xy : Summable (fun j : Idx => ‖(x - y) j‖ ^ (2 : ENNReal).toReal) :=
          (lp.hasSum_norm hp (x - y)).summable
        have hsum_y : Summable (fun j : Idx => ‖y j‖ ^ (2 : ENNReal).toReal) :=
          (lp.hasSum_norm hp y).summable
        have htsum_eq : (∑' j : Idx, ‖(x - y) j‖ ^ (2 : ENNReal).toReal) +
            (∑' j : Idx, ‖y j‖ ^ (2 : ENNReal).toReal) =
              ∑' j : Idx, ‖x j‖ ^ (2 : ENNReal).toReal := by
          rw [← hsum_xy.tsum_add hsum_y]
          exact tsum_congr hxy_app
        have hy_tsum : (∑' j : Idx, ‖y j‖ ^ (2 : ENNReal).toReal) =
            ∑ j ∈ S, ‖x j‖ ^ (2 : ENNReal).toReal := by
          have : ∀ j : Idx, ‖y j‖ ^ (2 : ENNReal).toReal =
              if j ∈ S then ‖x j‖ ^ (2 : ENNReal).toReal else 0 := fun j => by
            rw [hy_app j]
            split_ifs <;> simp
          simp_rw [this]
          refine (tsum_eq_sum (s := S) fun j hj => if_neg hj).trans ?_
          exact Finset.sum_congr rfl fun j hj => if_pos hj
        have hnorm_sq : ‖x - y‖ ^ 2 < (ε / 2) ^ 2 := by
          have h2 : ‖x - y‖ ^ (2 : ENNReal).toReal = ‖x - y‖ ^ 2 := by norm_num
          rw [← h2, lp.norm_eq_tsum_rpow hp]
          have hpow : ∀ r : ℝ, 0 ≤ r → (r ^ (1 / (2 : ENNReal).toReal)) ^ (2 : ENNReal).toReal = r :=
            fun r hr => by rw [← Real.rpow_mul hr]; norm_num
          rw [hpow _ (tsum_nonneg fun _ => by positivity)]
          linarith
        nlinarith [norm_nonneg (x - y)]
      exact lt_of_le_of_lt hdist_le (by linarith)
    · have hF : {g : X | ∀ a ∈ F, g a = f a} = ⋂ a ∈ F, {g : X | g a = f a} := by
        ext g; simp
      rw [hF]
      refine isOpen_biInter_finset fun a _ => ?_
      exact (isOpen_discrete ({f a} : Set ℕ)).preimage (@continuous_apply ℝ (fun _ => ℕ) _ a)
  have hΦ_inj : Function.Injective Φ := by
    intro f g hfg
    ext a
    have h1 : Φ f (lp.single (E := fun _ : Idx => ℂ) 2 (a, 0) (1 : ℂ)) =
        Φ g (lp.single (E := fun _ : Idx => ℂ) 2 (a, 0) (1 : ℂ)) := by
      rw [hfg]
    simp only [Φ, permUnit_single, swapPerm, Equiv.coe_fn_mk, ↓reduceIte] at h1
    by_contra hne
    have hne' : ((a, f a + 1) : Idx) ≠ (a, g a + 1) := by simp [hne]
    have hd := dist_single_ge_one hne'
    rw [h1, dist_self] at hd
    linarith
  have hΦ_ind : IsInducing Φ := by
    rw [isInducing_iff_nhds]
    intro f
    refine le_antisymm hΦ_cont.continuousAt.tendsto.le_comap ?_
    intro W hW
    rw [Filter.mem_comap]
    rw [nhds_pi, Filter.mem_pi] at hW
    rcases hW with ⟨I, hI_fin, V, hV, hIV⟩
    let F : Finset ℝ := hI_fin.toFinset
    let O : Set (H ≃ₗᵢ[ℂ] H) :=
      ⋂ a ∈ F, {U : H ≃ₗᵢ[ℂ] H | dist (U (lp.single (E := fun _ : Idx => ℂ) 2 (a, 0) (1 : ℂ)))
        (lp.single (E := fun _ : Idx => ℂ) 2 (a, f a + 1) (1 : ℂ)) < 1}
    refine ⟨O, ?_, fun g hg => hIV ?_⟩
    · refine IsOpen.mem_nhds ?_ ?_
      · refine isOpen_biInter_finset fun a _ => ?_
        have hev : Continuous (fun U : H ≃ₗᵢ[ℂ] H =>
            U (lp.single (E := fun _ : Idx => ℂ) 2 (a, 0) (1 : ℂ))) :=
          (continuous_apply _).comp continuous_induced_dom
        exact isOpen_lt (hev.dist continuous_const) continuous_const
      · simp only [O, mem_iInter, mem_setOf_eq]
        intro a _
        simp only [Φ, permUnit_single, swapPerm, Equiv.coe_fn_mk, ↓reduceIte, dist_self]
        norm_num
    · intro a haI
      have haF : a ∈ F := hI_fin.mem_toFinset.mpr haI
      have hga : dist (Φ g (lp.single (E := fun _ : Idx => ℂ) 2 (a, 0) (1 : ℂ)))
          (lp.single (E := fun _ : Idx => ℂ) 2 (a, f a + 1) (1 : ℂ)) < 1 :=
        mem_iInter₂.mp hg a haF
      simp only [Φ, permUnit_single, swapPerm, Equiv.coe_fn_mk, ↓reduceIte] at hga
      have heq : g a = f a := by
        by_contra hne
        have hd := dist_single_ge_one (show ((a, g a + 1) : Idx) ≠ (a, f a + 1) by simp [hne])
        linarith
      rw [heq]
      exact mem_of_mem_nhds (hV a)
  have hΦ_closed : IsClosed (Set.range Φ) := by
    rw [← closure_subset_iff_isClosed]
    intro U hU
    have h_ex : ∀ a : ℝ, ∃ k : ℕ, U (lp.single (E := fun _ : Idx => ℂ) 2 (a, 0) (1 : ℂ)) =
        lp.single (E := fun _ : Idx => ℂ) 2 (a, k + 1) (1 : ℂ) := by
      intro a
      let Sa : Set H := Set.range (fun k : ℕ => lp.single (E := fun _ : Idx => ℂ) 2 (a, k + 1) (1 : ℂ))
      have hSa_cl : IsClosed Sa := by
        rw [← closure_subset_iff_isClosed]
        intro w hw
        obtain ⟨x, hxSa, hxw⟩ := Metric.mem_closure_iff.mp hw (1 / 3) (by norm_num)
        suffices w = x by rwa [this]
        rw [← dist_eq_zero]
        refine le_antisymm (le_of_forall_pos_le_add fun δ hδ => ?_) dist_nonneg
        obtain ⟨y, hySa, hyw⟩ := Metric.mem_closure_iff.mp hw (min δ (1 / 3)) (lt_min hδ (by norm_num))
        have hxy : dist x y < 1 := calc
          dist x y ≤ dist x w + dist w y := dist_triangle _ _ _
          _ = dist w x + dist w y := by rw [dist_comm x w]
          _ < 1 / 3 + 1 / 3 := add_lt_add hxw (lt_of_lt_of_le hyw (min_le_right _ _))
          _ < 1 := by norm_num
        have hxy_eq : x = y := by
          rcases hxSa with ⟨k₁, rfl⟩
          rcases hySa with ⟨k₂, rfl⟩
          by_contra hne
          have hne' : ((a, k₁ + 1) : Idx) ≠ (a, k₂ + 1) := fun h => hne (by simp_all)
          have := dist_single_ge_one hne'
          linarith
        rw [hxy_eq]
        exact (lt_of_lt_of_le hyw (min_le_left _ _)).le.trans (by linarith)
      have hev : Continuous (fun V : H ≃ₗᵢ[ℂ] H =>
          V (lp.single (E := fun _ : Idx => ℂ) 2 (a, 0) (1 : ℂ))) :=
        (continuous_apply _).comp continuous_induced_dom
      have hmem : U (lp.single (E := fun _ : Idx => ℂ) 2 (a, 0) (1 : ℂ)) ∈ closure Sa := by
        have hsub : (fun V : H ≃ₗᵢ[ℂ] H =>
            V (lp.single (E := fun _ : Idx => ℂ) 2 (a, 0) (1 : ℂ))) '' Set.range Φ ⊆ Sa := by
          rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩
          exact ⟨f a, by simp [Φ, permUnit_single, swapPerm]⟩
        exact closure_mono hsub (mem_closure_image hev.continuousAt hU)
      obtain ⟨k, hk⟩ := hSa_cl.closure_subset hmem
      exact ⟨k, hk.symm⟩
    choose f hf using h_ex
    refine ⟨f, ?_⟩
    have h_sing : ∀ i : Idx, U (lp.single (E := fun _ : Idx => ℂ) 2 i (1 : ℂ)) =
        Φ f (lp.single (E := fun _ : Idx => ℂ) 2 i (1 : ℂ)) := by
      rintro ⟨a, k⟩
      rw [← dist_eq_zero]
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) dist_nonneg
      let O : Set (H ≃ₗᵢ[ℂ] H) :=
        {V | dist (V (lp.single (E := fun _ : Idx => ℂ) 2 (a, 0) (1 : ℂ)))
          (lp.single (E := fun _ : Idx => ℂ) 2 (a, f a + 1) (1 : ℂ)) < 1} ∩
        {V | dist (V (lp.single (E := fun _ : Idx => ℂ) 2 (a, k) (1 : ℂ)))
          (U (lp.single (E := fun _ : Idx => ℂ) 2 (a, k) (1 : ℂ))) < ε}
      have hO_open : IsOpen O := by
        have hev0 : Continuous (fun V : H ≃ₗᵢ[ℂ] H =>
            V (lp.single (E := fun _ : Idx => ℂ) 2 (a, 0) (1 : ℂ))) :=
          (continuous_apply _).comp continuous_induced_dom
        have hevk : Continuous (fun V : H ≃ₗᵢ[ℂ] H =>
            V (lp.single (E := fun _ : Idx => ℂ) 2 (a, k) (1 : ℂ))) :=
          (continuous_apply _).comp continuous_induced_dom
        exact (isOpen_lt (hev0.dist continuous_const) continuous_const).inter
          (isOpen_lt (hevk.dist continuous_const) continuous_const)
      have hUO : U ∈ O := by
        refine ⟨?_, ?_⟩
        · simp [hf a]
        · simpa [dist_self]
      obtain ⟨V, hgO, ⟨g, rfl⟩⟩ := mem_closure_iff.mp hU O hO_open hUO
      have hga : g a = f a := by
        have h1 := hgO.1
        simp only [mem_setOf_eq, Φ, permUnit_single, swapPerm, Equiv.coe_fn_mk, ↓reduceIte] at h1
        by_contra hne
        have := dist_single_ge_one (show ((a, g a + 1) : Idx) ≠ (a, f a + 1) by simp [hne])
        linarith
      have hgf_k : Φ g (lp.single (E := fun _ : Idx => ℂ) 2 (a, k) (1 : ℂ)) =
          Φ f (lp.single (E := fun _ : Idx => ℂ) 2 (a, k) (1 : ℂ)) := by
        simp only [Φ, permUnit_single, swapPerm, Equiv.coe_fn_mk, hga]
      have h2 := hgO.2
      simp only [mem_setOf_eq, hgf_k] at h2
      rw [dist_comm] at h2
      linarith
    ext x j
    have hj_symm : U.symm (lp.single (E := fun _ : Idx => ℂ) 2 j (1 : ℂ)) =
        (Φ f).symm (lp.single (E := fun _ : Idx => ℂ) 2 j (1 : ℂ)) := by
      have h1 := h_sing (swapPerm f j)
      have h2 : Φ f (lp.single (E := fun _ : Idx => ℂ) 2 (swapPerm f j) (1 : ℂ)) =
          lp.single (E := fun _ : Idx => ℂ) 2 j (1 : ℂ) := by
        simp only [Φ, permUnit_single]
        congr 1
        exact (swapPerm f).apply_symm_apply j
      rw [h2] at h1
      have h3 : U.symm (lp.single (E := fun _ : Idx => ℂ) 2 j (1 : ℂ)) =
          lp.single (E := fun _ : Idx => ℂ) 2 (swapPerm f j) (1 : ℂ) := by
        rw [← h1, U.symm_apply_apply]
      rw [h3, Φ_symm]
      simp only [Φ, permUnit_single]
    have hU_inner : (U x) j = inner ℂ (lp.single (E := fun _ : Idx => ℂ) 2 j (1 : ℂ)) (U x) := by
      rw [lp.inner_single_left]; simp
    have hΦ_inner : (Φ f x) j = inner ℂ (lp.single (E := fun _ : Idx => ℂ) 2 j (1 : ℂ)) (Φ f x) := by
      rw [lp.inner_single_left]; simp
    rw [hΦ_inner, hU_inner]
    calc inner ℂ (lp.single (E := fun _ : Idx => ℂ) 2 j (1 : ℂ)) (Φ f x)
        = inner ℂ ((Φ f) ((Φ f).symm (lp.single (E := fun _ : Idx => ℂ) 2 j (1 : ℂ)))) (Φ f x) := by
            rw [(Φ f).apply_symm_apply]
      _ = inner ℂ ((Φ f).symm (lp.single (E := fun _ : Idx => ℂ) 2 j (1 : ℂ))) x :=
            (Φ f).inner_map_map _ _
      _ = inner ℂ (U.symm (lp.single (E := fun _ : Idx => ℂ) 2 j (1 : ℂ))) x := by rw [hj_symm]
      _ = inner ℂ (U (U.symm (lp.single (E := fun _ : Idx => ℂ) 2 j (1 : ℂ)))) (U x) :=
            ((U).inner_map_map _ _).symm
      _ = inner ℂ (lp.single (E := fun _ : Idx => ℂ) 2 j (1 : ℂ)) (U x) := by
            rw [U.apply_symm_apply]
  have hΦ_cl_emb : IsClosedEmbedding Φ := ⟨⟨hΦ_ind, hΦ_inj⟩, hΦ_closed⟩
  have : ParacompactSpace X := hΦ_cl_emb.paracompactSpace
  have : NormalSpace X := NormalSpace.of_paracompactSpace_r1Space
  exact not_normalSpace_pi_nat inferInstance

end OMA.S_mo_331651.Proof

theorem OMA.solution : type_of% @OMA.S_mo_331651.main :=
  OMA.S_mo_331651.Proof.main_proof
