import OMAStatements.S_mo_325850
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Semicontinuity.Basic

open OMA.S_mo_325850

/-! ### General `EReal` and envelope helpers -/

private lemma ereal_le_of_forall_coe_lt {x y : EReal}
    (h : ∀ r : ℝ, (r : EReal) < x → (r : EReal) ≤ y) : x ≤ y := by
  induction x using EReal.rec with
  | bot => exact bot_le
  | coe a =>
    induction y using EReal.rec with
    | bot =>
      have h1 := h (a - 1) (EReal.coe_lt_coe_iff.mpr (by linarith))
      exact absurd (le_bot_iff.mp h1) (EReal.coe_ne_bot _)
    | top => exact le_top
    | coe b =>
      refine EReal.coe_le_coe_iff.mpr ?_
      by_contra hlt
      push Not at hlt
      have h1 := EReal.coe_le_coe_iff.mp
        (h ((a + b) / 2) (EReal.coe_lt_coe_iff.mpr (by linarith)))
      linarith
  | top =>
    induction y using EReal.rec with
    | bot =>
      have h1 := h 0 (EReal.coe_lt_top 0)
      exact absurd h1 (by simp)
    | top => exact le_rfl
    | coe b =>
      have h1 := h (b + 1) (EReal.coe_lt_top (b + 1))
      have h2 := EReal.coe_le_coe_iff.mp h1
      linarith

private lemma ereal_coe_le_of_forall_le_coe {a : ℝ} {x : EReal} (hbot : x ≠ ⊥)
    (h : ∀ t : ℝ, x ≤ (t : EReal) → a ≤ t) : (a : EReal) ≤ x := by
  induction x using EReal.rec with
  | bot => exact absurd rfl hbot
  | top => exact le_top
  | coe s => exact EReal.coe_le_coe_iff.mpr (h s le_rfl)

private lemma isConvexEReal_iSup {H : Type*} [AddCommMonoid H] [Module ℝ H] {ι : Sort*}
    {F : ι → H → EReal} (hF : ∀ i, IsConvexEReal (F i)) :
    IsConvexEReal (fun x => ⨆ i, F i x) := by
  have heq : {p : H × ℝ | (⨆ i, F i p.1) ≤ (p.2 : EReal)} =
      ⋂ i, {p : H × ℝ | F i p.1 ≤ (p.2 : EReal)} := by
    ext p
    simp [iSup_le_iff]
  rw [IsConvexEReal, heq]
  exact convex_iInter hF

private lemma isConvexEReal_convEnv {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (g : H → EReal) : IsConvexEReal (convEnv g) :=
  isConvexEReal_iSup fun _ => isConvexEReal_iSup fun hf => isConvexEReal_iSup fun _ => hf

private lemma isConvexEReal_lscConvEnv {H : Type*} [AddCommMonoid H] [Module ℝ H]
    [TopologicalSpace H] (g : H → EReal) : IsConvexEReal (lscConvEnv g) :=
  isConvexEReal_iSup fun _ => isConvexEReal_iSup fun hf =>
    isConvexEReal_iSup fun _ => isConvexEReal_iSup fun _ => hf

private lemma lowerSemicontinuous_lscConvEnv {H : Type*} [AddCommMonoid H] [Module ℝ H]
    [TopologicalSpace H] (g : H → EReal) : LowerSemicontinuous (lscConvEnv g) :=
  lowerSemicontinuous_iSup fun _ => lowerSemicontinuous_iSup fun _ =>
    lowerSemicontinuous_iSup fun hlsc => lowerSemicontinuous_iSup fun _ => hlsc

private lemma convEnv_le {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (g : H → EReal) (x : H) : convEnv g x ≤ g x :=
  iSup_le fun _ => iSup_le fun _ => iSup_le fun hle => hle x

private lemma lscConvEnv_le {H : Type*} [AddCommMonoid H] [Module ℝ H] [TopologicalSpace H]
    (g : H → EReal) (x : H) : lscConvEnv g x ≤ g x :=
  iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun hle => hle x

private lemma le_convEnv {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {g f : H → EReal} (hf : IsConvexEReal f) (hle : ∀ y, f y ≤ g y) (x : H) :
    f x ≤ convEnv g x :=
  le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le hle le_rfl))

private lemma le_lscConvEnv {H : Type*} [AddCommMonoid H] [Module ℝ H] [TopologicalSpace H]
    {g f : H → EReal} (hf : IsConvexEReal f) (hlsc : LowerSemicontinuous f)
    (hle : ∀ y, f y ≤ g y) (x : H) : f x ≤ lscConvEnv g x :=
  le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le hlsc (le_iSup_of_le hle le_rfl)))

private lemma lscConvEnv_le_convEnv {H : Type*} [AddCommMonoid H] [Module ℝ H] [TopologicalSpace H]
    (g : H → EReal) (x : H) : lscConvEnv g x ≤ convEnv g x :=
  le_convEnv (isConvexEReal_lscConvEnv g) (lscConvEnv_le g) x

private lemma isConvexEReal_const {H : Type*} [AddCommMonoid H] [Module ℝ H] (c : ℝ) :
    IsConvexEReal (fun _ : H => (c : EReal)) := by
  intro ⟨x, r⟩ hr ⟨y, s⟩ hs a b ha hb hab
  have hr' : c ≤ r := EReal.coe_le_coe_iff.mp hr
  have hs' : c ≤ s := EReal.coe_le_coe_iff.mp hs
  show (c : EReal) ≤ ((a * r + b * s : ℝ) : EReal)
  refine EReal.coe_le_coe_iff.mpr ?_
  calc c = (a + b) * c := by rw [hab, one_mul]
    _ = a * c + b * c := by ring
    _ ≤ a * r + b * s :=
      add_le_add (mul_le_mul_of_nonneg_left hr' ha) (mul_le_mul_of_nonneg_left hs' hb)

private lemma isConvexEReal_affine {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a : H) (b : ℝ) :
    IsConvexEReal (fun x : H => ((@inner ℝ H _ a x + b : ℝ) : EReal)) := by
  intro ⟨x, r⟩ hr ⟨y, s⟩ hs t u ht hu htu
  have hr' : @inner ℝ H _ a x + b ≤ r := EReal.coe_le_coe_iff.mp hr
  have hs' : @inner ℝ H _ a y + b ≤ s := EReal.coe_le_coe_iff.mp hs
  show ((@inner ℝ H _ a (t • x + u • y) + b : ℝ) : EReal) ≤ ((t * r + u * s : ℝ) : EReal)
  rw [EReal.coe_le_coe_iff, inner_add_right, inner_smul_right, inner_smul_right]
  calc t * @inner ℝ H _ a x + u * @inner ℝ H _ a y + b
      = t * @inner ℝ H _ a x + u * @inner ℝ H _ a y + (t + u) * b := by rw [htu, one_mul]
    _ = t * (@inner ℝ H _ a x + b) + u * (@inner ℝ H _ a y + b) := by ring
    _ ≤ t * r + u * s :=
      add_le_add (mul_le_mul_of_nonneg_left hr' ht) (mul_le_mul_of_nonneg_left hs' hu)

private lemma lowerSemicontinuous_affine {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a : H) (b : ℝ) :
    LowerSemicontinuous (fun x : H => ((@inner ℝ H _ a x + b : ℝ) : EReal)) :=
  (continuous_coe_real_ereal.comp
    ((continuous_const.inner continuous_id).add continuous_const)).lowerSemicontinuous

private lemma fenchelConj_le_coe_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : H → EReal) (y : H) (t : ℝ) :
    fenchelConj g y ≤ (t : EReal) ↔
      ∀ z : H, ((@inner ℝ H _ y z - t : ℝ) : EReal) ≤ g z := by
  rw [fenchelConj, iSup_le_iff]
  constructor
  · intro h z
    specialize h z
    generalize hg : g z = v at h ⊢
    induction v using EReal.rec with
    | bot =>
      rw [EReal.coe_sub_bot] at h
      exact absurd h (not_le.mpr (EReal.coe_lt_top t))
    | top => exact le_top
    | coe s =>
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at h
      exact EReal.coe_le_coe_iff.mpr (by linarith)
  · intro h z
    specialize h z
    generalize hg : g z = v at h ⊢
    induction v using EReal.rec with
    | bot => exact absurd (le_bot_iff.mp h) (EReal.coe_ne_bot _)
    | top =>
      rw [EReal.sub_top]
      exact bot_le
    | coe s =>
      rw [EReal.coe_le_coe_iff] at h
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith

private lemma fenchelConj_fenchelConj_eq_fenchelBiconj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (g : H → EReal) (x : H) :
    fenchelConj (fenchelConj g) x = fenchelBiconj g x := by
  apply le_antisymm
  · rw [fenchelConj]
    refine iSup_le fun y => ?_
    generalize hy : fenchelConj g y = v
    induction v using EReal.rec with
    | top =>
      rw [EReal.sub_top]
      exact bot_le
    | coe t =>
      have hmin : ∀ z : H, ((@inner ℝ H _ y z + (-t) : ℝ) : EReal) ≤ g z := by
        intro z
        simpa [sub_eq_add_neg] using (fenchelConj_le_coe_iff g y t).mp hy.le z
      have hval : ((@inner ℝ H _ x y : ℝ) : EReal) - (t : EReal) =
          ((@inner ℝ H _ y x + (-t) : ℝ) : EReal) := by
        rw [← EReal.coe_sub, real_inner_comm, sub_eq_add_neg]
      rw [hval]
      exact le_iSup_of_le y (le_iSup_of_le (-t) (le_iSup_of_le hmin le_rfl))
    | bot =>
      rw [EReal.coe_sub_bot]
      refine ereal_le_of_forall_coe_lt fun r _ => ?_
      let b : ℝ := r - @inner ℝ H _ y x
      have hmin : ∀ z : H, ((@inner ℝ H _ y z + b : ℝ) : EReal) ≤ g z := by
        intro z
        have hle : fenchelConj g y ≤ (-b : EReal) := by rw [hy]; exact bot_le
        simpa [sub_neg_eq_add] using (fenchelConj_le_coe_iff g y (-b)).mp hle z
      have hval : (r : EReal) = ((@inner ℝ H _ y x + b : ℝ) : EReal) := by
        dsimp [b]; congr 1; ring
      rw [hval]
      exact le_iSup_of_le y (le_iSup_of_le b (le_iSup_of_le hmin le_rfl))
  · rw [fenchelBiconj]
    refine iSup_le fun y => iSup_le fun b => iSup_le fun hmin => ?_
    have hconj : fenchelConj g y ≤ (-b : EReal) :=
      (fenchelConj_le_coe_iff g y (-b)).mpr (by simpa [sub_neg_eq_add] using hmin)
    have hval : ((@inner ℝ H _ y x + b : ℝ) : EReal) =
        ((@inner ℝ H _ x y : ℝ) : EReal) - ((-b : ℝ) : EReal) := by
      rw [← EReal.coe_sub, real_inner_comm, sub_neg_eq_add]
    rw [hval]
    exact (EReal.sub_le_sub le_rfl hconj).trans
      (le_iSup (fun y => ((@inner ℝ H _ x y : ℝ) : EReal) - fenchelConj g y) y)

/-! ### Part 1: Fenchel–Moreau envelope identity on any real Hilbert space -/

private lemma fenchelBiconj_le_lscConvEnv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (g : H → EReal) (x : H) :
    fenchelBiconj g x ≤ lscConvEnv g x := by
  rw [fenchelBiconj]
  refine iSup_le fun y => iSup_le fun b => iSup_le fun hmin => ?_
  exact le_lscConvEnv (isConvexEReal_affine y b) (lowerSemicontinuous_affine y b) hmin x

private lemma lscConvEnv_le_fenchelBiconj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (g : H → EReal)
    (haff : ∃ (a : H) (b : ℝ), ∀ x : H, ((@inner ℝ H _ a x + b : ℝ) : EReal) ≤ g x)
    (x₀ : H) : lscConvEnv g x₀ ≤ fenchelBiconj g x₀ := by
  obtain ⟨a, b, hab⟩ := haff
  set h := lscConvEnv g
  have hh_conv : IsConvexEReal h := isConvexEReal_lscConvEnv g
  have hh_lsc : LowerSemicontinuous h := lowerSemicontinuous_lscConvEnv g
  have hh_le : ∀ z, h z ≤ g z := lscConvEnv_le g
  have hh_aff : ∀ z, ((@inner ℝ H _ a z + b : ℝ) : EReal) ≤ h z :=
    fun z => le_lscConvEnv (isConvexEReal_affine a b) (lowerSemicontinuous_affine a b) hab z
  have hh_ne_bot : ∀ z, h z ≠ ⊥ := fun z hbot => by
    have := hh_aff z
    rw [hbot] at this
    exact absurd this (by simp)
  refine ereal_le_of_forall_coe_lt fun r hr => ?_
  set epi : Set (H × ℝ) := {p : H × ℝ | h p.1 ≤ (p.2 : EReal)}
  by_cases hepi : epi.Nonempty
  · obtain ⟨⟨z₀, t₀⟩, hz₀⟩ := hepi
    have hclosed : IsClosed epi := by
      have h1 : IsClosed {p : H × EReal | h p.1 ≤ p.2} := hh_lsc.isClosed_epigraph
      have hcont : Continuous (fun p : H × ℝ => (p.1, (p.2 : EReal))) :=
        continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd)
      exact h1.preimage hcont
    have hnotmem : (x₀, r) ∉ epi := not_le.mpr hr
    obtain ⟨L, u, hLx₀, hLepi⟩ := geometric_hahn_banach_point_closed hh_conv hclosed hnotmem
    let L₁ : StrongDual ℝ H := L.comp (ContinuousLinearMap.inl ℝ H ℝ)
    let w : H := (InnerProductSpace.toDual ℝ H).symm L₁
    let α : ℝ := L (0, 1)
    have hL : ∀ p : H × ℝ, L p = @inner ℝ H _ w p.1 + α * p.2 := by
      intro ⟨z, t⟩
      have hsplit : (z, t) = (z, (0 : ℝ)) + t • ((0 : H), (1 : ℝ)) := by
        ext <;> simp
      have hw : L (z, 0) = @inner ℝ H _ w z := by
        change L₁ z = @inner ℝ H _ ((InnerProductSpace.toDual ℝ H).symm L₁) z
        rw [InnerProductSpace.toDual_symm_apply]
      calc L (z, t)
          = L ((z, (0 : ℝ)) + t • ((0 : H), (1 : ℝ))) := congrArg L hsplit
        _ = L (z, 0) + t * L (0, 1) := by rw [map_add, map_smul, smul_eq_mul]
        _ = @inner ℝ H _ w z + α * t := by rw [hw]; dsimp [α]; ring
    have h1 : @inner ℝ H _ w x₀ + α * r < u := by simpa [hL] using hLx₀
    have h2 : ∀ (z : H) (t : ℝ), h z ≤ (t : EReal) → u < @inner ℝ H _ w z + α * t :=
      fun z t ht => by simpa [hL] using hLepi (z, t) ht
    have hα_nonneg : 0 ≤ α := by
      by_contra hneg
      push Not at hneg
      let s : ℝ := max 0 ((@inner ℝ H _ w z₀ + α * t₀ - u) / (-α)) + 1
      have hs0 : 0 ≤ s := by dsimp [s]; positivity
      have hmem : h z₀ ≤ ((t₀ + s : ℝ) : EReal) :=
        hz₀.trans (EReal.coe_le_coe_iff.mpr (by linarith))
      have hlt := h2 z₀ (t₀ + s) hmem
      have hs_gt : (@inner ℝ H _ w z₀ + α * t₀ - u) / (-α) < s := by
        dsimp [s]; linarith [le_max_right 0 ((@inner ℝ H _ w z₀ + α * t₀ - u) / (-α))]
      have hmul : @inner ℝ H _ w z₀ + α * t₀ - u < s * (-α) :=
        (div_lt_iff₀ (by linarith : 0 < -α)).mp hs_gt
      linarith
    rcases lt_or_eq_of_le hα_nonneg with hα_pos | hα_zero
    · let y : H := -(α⁻¹) • w
      let c : ℝ := u / α
      have hmin : ∀ z : H, ((@inner ℝ H _ y z + c : ℝ) : EReal) ≤ g z := by
        intro z
        refine (ereal_coe_le_of_forall_le_coe (hh_ne_bot z) fun t ht => ?_).trans (hh_le z)
        have hlt := h2 z t ht
        have hinner : @inner ℝ H _ y z = -(α⁻¹ * @inner ℝ H _ w z) := by
          simp [y, inner_smul_left]
        rw [hinner]
        have hdiv : u / α < (@inner ℝ H _ w z + α * t) / α :=
          div_lt_div_of_pos_right hlt hα_pos
        have hcalc : (@inner ℝ H _ w z + α * t) / α = α⁻¹ * @inner ℝ H _ w z + t := by
          field_simp [hα_pos.ne']
        linarith
      have hval : r ≤ @inner ℝ H _ y x₀ + c := by
        have hinner : @inner ℝ H _ y x₀ = -(α⁻¹ * @inner ℝ H _ w x₀) := by
          simp [y, inner_smul_left]
        rw [hinner]
        have hdiv : (@inner ℝ H _ w x₀ + α * r) / α < u / α :=
          div_lt_div_of_pos_right h1 hα_pos
        have hcalc : (@inner ℝ H _ w x₀ + α * r) / α = α⁻¹ * @inner ℝ H _ w x₀ + r := by
          field_simp [hα_pos.ne']
        linarith
      exact (EReal.coe_le_coe_iff.mpr hval).trans
        (le_iSup_of_le y (le_iSup_of_le c (le_iSup_of_le hmin le_rfl)))
    · have h1' : @inner ℝ H _ w x₀ < u := by
        rw [← hα_zero, zero_mul, add_zero] at h1
        exact h1
      let δ : ℝ := u - @inner ℝ H _ w x₀
      have hδ : 0 < δ := by dsimp [δ]; linarith
      let M : ℝ := max 0 ((r - (@inner ℝ H _ a x₀ + b)) / δ)
      have hM0 : 0 ≤ M := le_max_left _ _
      let y : H := a - M • w
      let c : ℝ := b + M * u
      have hmin : ∀ z : H, ((@inner ℝ H _ y z + c : ℝ) : EReal) ≤ g z := by
        intro z
        refine (ereal_coe_le_of_forall_le_coe (hh_ne_bot z) fun t ht => ?_).trans (hh_le z)
        have hlt : u < @inner ℝ H _ w z := by
          have := h2 z t ht
          rw [← hα_zero, zero_mul, add_zero] at this
          exact this
        have hbase : @inner ℝ H _ a z + b ≤ t :=
          EReal.coe_le_coe_iff.mp ((hh_aff z).trans ht)
        have hinner : @inner ℝ H _ y z = @inner ℝ H _ a z - M * @inner ℝ H _ w z := by
          simp [y, inner_sub_left, inner_smul_left]
        rw [hinner]
        have hneg : M * (u - @inner ℝ H _ w z) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hM0 (by linarith)
        linarith
      have hval : r ≤ @inner ℝ H _ y x₀ + c := by
        have hinner : @inner ℝ H _ y x₀ = @inner ℝ H _ a x₀ - M * @inner ℝ H _ w x₀ := by
          simp [y, inner_sub_left, inner_smul_left]
        rw [hinner]
        have hMge : (r - (@inner ℝ H _ a x₀ + b)) / δ ≤ M := le_max_right _ _
        have hmul : r - (@inner ℝ H _ a x₀ + b) ≤ M * δ := by
          rwa [div_le_iff₀ hδ] at hMge
        dsimp [c, δ] at hmul ⊢
        linarith
      exact (EReal.coe_le_coe_iff.mpr hval).trans
        (le_iSup_of_le y (le_iSup_of_le c (le_iSup_of_le hmin le_rfl)))
  · rw [Set.not_nonempty_iff_eq_empty] at hepi
    have htop : ∀ z : H, g z = ⊤ := by
      intro z
      have hz_top : h z = ⊤ := by
        generalize hzv : h z = v
        induction v using EReal.rec with
        | bot => exact absurd hzv (hh_ne_bot z)
        | top => rfl
        | coe s =>
          have hmem : (z, s) ∈ epi := by simp [epi, hzv]
          rw [hepi] at hmem
          exact hmem.elim
      exact top_unique (hz_top ▸ hh_le z)
    have hmin : ∀ z : H, ((@inner ℝ H _ (0 : H) z + r : ℝ) : EReal) ≤ g z := by
      intro z; rw [htop z]; exact le_top
    have hval : (r : EReal) = ((@inner ℝ H _ (0 : H) x₀ + r : ℝ) : EReal) := by
      simp
    rw [hval]
    exact le_iSup_of_le (0 : H) (le_iSup_of_le r (le_iSup_of_le hmin le_rfl))

private lemma part1 (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (g : H → EReal)
    (haff : ∃ (a : H) (b : ℝ), ∀ x : H, ((@inner ℝ H _ a x + b : ℝ) : EReal) ≤ g x) :
    IsConvexEReal (lscConvEnv g) ∧
    LowerSemicontinuous (lscConvEnv g) ∧
    (∀ x : H, lscConvEnv g x ≤ g x) ∧
    (∀ x : H, fenchelConj (fenchelConj g) x = lscConvEnv g x) ∧
    (∀ x : H, fenchelBiconj g x = lscConvEnv g x) := by
  have hbiconj : ∀ x : H, fenchelBiconj g x = lscConvEnv g x := fun x =>
    le_antisymm (fenchelBiconj_le_lscConvEnv g x) (lscConvEnv_le_fenchelBiconj g haff x)
  refine ⟨isConvexEReal_lscConvEnv g, lowerSemicontinuous_lscConvEnv g, lscConvEnv_le g, ?_, hbiconj⟩
  intro x
  rw [fenchelConj_fenchelConj_eq_fenchelBiconj, hbiconj]

/-! ### Part 2: Finite-valued functions on `ℝⁿ` with an affine minorant -/

private lemma part2 (n : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (haff : ∃ (a : EuclideanSpace ℝ (Fin n)) (b : ℝ), ∀ x, @inner ℝ _ _ a x + b ≤ g x) :
    (∀ x, convEnv (fun z => (g z : EReal)) x ≠ ⊥ ∧
          convEnv (fun z => (g z : EReal)) x ≠ ⊤) ∧
    Continuous (fun x => (convEnv (fun z => (g z : EReal)) x).toReal) ∧
    (∀ x, fenchelConj (fenchelConj (fun z => (g z : EReal))) x =
          convEnv (fun z => (g z : EReal)) x) := by
  obtain ⟨a, b, hab⟩ := haff
  let gE : EuclideanSpace ℝ (Fin n) → EReal := fun z => (g z : EReal)
  have haffE : ∀ z, ((@inner ℝ _ _ a z + b : ℝ) : EReal) ≤ gE z :=
    fun z => EReal.coe_le_coe_iff.mpr (hab z)
  have hfin : ∀ x, convEnv gE x ≠ ⊥ ∧ convEnv gE x ≠ ⊤ := by
    intro x
    constructor
    · intro hbot
      have h1 := le_convEnv (isConvexEReal_affine a b) haffE x
      rw [hbot] at h1
      exact absurd h1 (by simp)
    · intro htop
      have h1 := convEnv_le gE x
      rw [htop] at h1
      exact absurd h1 (not_le.mpr (EReal.coe_lt_top (g x)))
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => (convEnv gE x).toReal
  have hcoe : ∀ x, (φ x : EReal) = convEnv gE x :=
    fun x => EReal.coe_toReal (hfin x).2 (hfin x).1
  have hconv_φ : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ t u ht hu htu
    have hcvx := isConvexEReal_convEnv gE
    have hx : (x, φ x) ∈ {p : EuclideanSpace ℝ (Fin n) × ℝ | convEnv gE p.1 ≤ (p.2 : EReal)} := by
      simp [hcoe]
    have hy : (y, φ y) ∈ {p : EuclideanSpace ℝ (Fin n) × ℝ | convEnv gE p.1 ≤ (p.2 : EReal)} := by
      simp [hcoe]
    have hcomb := hcvx hx hy ht hu htu
    change convEnv gE (t • x + u • y) ≤ ((t * φ x + u * φ y : ℝ) : EReal) at hcomb
    rw [← hcoe] at hcomb
    exact EReal.coe_le_coe_iff.mp hcomb
  have hcont_φ : Continuous φ :=
    continuousOn_univ.mp (hconv_φ.continuousOn isOpen_univ)
  have hlsc_conv : LowerSemicontinuous (convEnv gE) := by
    have heq : convEnv gE = fun x => (φ x : EReal) := funext fun x => (hcoe x).symm
    rw [heq]
    exact (continuous_coe_real_ereal.comp hcont_φ).lowerSemicontinuous
  refine ⟨hfin, hcont_φ, ?_⟩
  intro x
  have h1 := (part1 (EuclideanSpace ℝ (Fin n)) gE ⟨a, b, haffE⟩).2.2.2.1 x
  rw [h1]
  exact le_antisymm (lscConvEnv_le_convEnv gE x)
    (le_lscConvEnv (isConvexEReal_convEnv gE) hlsc_conv (convEnv_le gE) x)

/-! ### Part 3: 1D extended-real counterexample -/

private lemma isConvexEReal_g₁ : IsConvexEReal g₁ := by
  intro ⟨x, r⟩ hr ⟨y, s⟩ hs a b ha hb hab
  have hx0 : 0 ≤ x := by
    by_contra hx
    push Not at hx
    have : g₁ x = ⊤ := by simp [g₁, not_lt.mpr hx.le, hx.ne]
    exact absurd (show (⊤ : EReal) ≤ (r : EReal) by rwa [← this]) (not_le.mpr (EReal.coe_lt_top r))
  have hy0 : 0 ≤ y := by
    by_contra hy
    push Not at hy
    have : g₁ y = ⊤ := by simp [g₁, not_lt.mpr hy.le, hy.ne]
    exact absurd (show (⊤ : EReal) ≤ (s : EReal) by rwa [← this]) (not_le.mpr (EReal.coe_lt_top s))
  have hr0 : 0 ≤ r := by
    have h0 : (0 : EReal) ≤ g₁ x := by
      unfold g₁; split_ifs <;> simp
    exact EReal.coe_le_coe_iff.mp (h0.trans hr)
  have hs0 : 0 ≤ s := by
    have h0 : (0 : EReal) ≤ g₁ y := by
      unfold g₁; split_ifs <;> simp
    exact EReal.coe_le_coe_iff.mp (h0.trans hs)
  show g₁ (a * x + b * y) ≤ ((a * r + b * s : ℝ) : EReal)
  by_cases hpos : 0 < a * x + b * y
  · simp only [g₁, if_pos hpos]
    exact EReal.coe_le_coe_iff.mpr (by nlinarith)
  · have hzero : a * x + b * y = 0 := by nlinarith
    have hax : a * x = 0 := by nlinarith
    have hby : b * y = 0 := by nlinarith
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hs
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1
        simpa using hr
      · have hx_eq : x = 0 := (mul_eq_zero.mp hax).resolve_left ha_pos.ne'
        have hy_eq : y = 0 := (mul_eq_zero.mp hby).resolve_left hb_pos.ne'
        subst hx_eq; subst hy_eq
        have hr1 : 1 ≤ r := by
          have : (1 : EReal) ≤ (r : EReal) := by simpa [g₁] using hr
          exact EReal.coe_le_coe_iff.mp this
        have hs1 : 1 ≤ s := by
          have : (1 : EReal) ≤ (s : EReal) := by simpa [g₁] using hs
          exact EReal.coe_le_coe_iff.mp this
        simp only [mul_zero, add_zero, g₁, lt_irrefl, ↓reduceIte]
        exact EReal.coe_le_coe_iff.mpr (by nlinarith)

private lemma part3 :
    convEnv g₁ = g₁ ∧
    ¬ LowerSemicontinuous (convEnv g₁) ∧
    lscConvEnv g₁ 0 = 0 ∧ convEnv g₁ 0 = 1 ∧ lscConvEnv g₁ 0 < convEnv g₁ 0 := by
  have hconv_eq : convEnv g₁ = g₁ := funext fun x =>
    le_antisymm (convEnv_le g₁ x) (le_convEnv isConvexEReal_g₁ (fun _ => le_rfl) x)
  have hval0 : convEnv g₁ 0 = 1 := by rw [hconv_eq]; simp [g₁]
  have hnot_lsc : ¬ LowerSemicontinuous (convEnv g₁) := by
    intro hlsc
    have hopen : IsOpen {x : ℝ | (0 : EReal) < convEnv g₁ x} := by
      simpa [Set.preimage, Set.mem_Ioi] using hlsc.isOpen_preimage 0
    have hmem0 : (0 : ℝ) ∈ {x : ℝ | (0 : EReal) < convEnv g₁ x} := by
      simp [hval0]
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hmem0
    have hpt : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      linarith
    have hgt := hball hpt
    rw [Set.mem_ofPred_eq, hconv_eq] at hgt
    have hpos : (0 : ℝ) < ε / 2 := by linarith
    simp [g₁, hpos] at hgt
  have hlsc0 : lscConvEnv g₁ 0 = 0 := by
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      have hopen : IsOpen {x : ℝ | (0 : EReal) < lscConvEnv g₁ x} := by
        simpa [Set.preimage, Set.mem_Ioi] using (lowerSemicontinuous_lscConvEnv g₁).isOpen_preimage 0
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hgt
      have hpt : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
        linarith
      have h1 : (0 : EReal) < lscConvEnv g₁ (ε / 2) := hball hpt
      have h2 : lscConvEnv g₁ (ε / 2) ≤ g₁ (ε / 2) := lscConvEnv_le g₁ (ε / 2)
      have h3 : g₁ (ε / 2) = 0 := by simp [g₁, show (0 : ℝ) < ε / 2 by linarith]
      rw [h3] at h2
      exact absurd (h1.trans_le h2) (lt_irrefl 0)
    · refine le_lscConvEnv (isConvexEReal_const 0) lowerSemicontinuous_const (fun y => ?_) 0
      unfold g₁; split_ifs <;> simp
  refine ⟨hconv_eq, hnot_lsc, hlsc0, hval0, ?_⟩
  rw [hlsc0, hval0]
  exact EReal.coe_lt_coe_iff.mpr (by norm_num)

/-! ### Part 4: Stronger 2D lower semicontinuous counterexample -/

private lemma isClosed_hyperbolaBranches : IsClosed hyperbolaBranches := by
  have heq : hyperbolaBranches =
      ({p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0 ∧ p 0 * p 1 = 1} ∪
       {p : EuclideanSpace ℝ (Fin 2) | p 0 ≤ 0 ∧ (-p 0) * p 1 = 1}) := by
    ext p
    simp only [hyperbolaBranches, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨h1.le, h2⟩
      · exact Or.inr ⟨h1.le, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · refine Or.inl ⟨lt_of_le_of_ne h1 ?_, h2⟩
        intro h0; rw [← h0, zero_mul] at h2; norm_num at h2
      · refine Or.inr ⟨lt_of_le_of_ne h1 ?_, h2⟩
        intro h0; rw [h0, neg_zero, zero_mul] at h2; norm_num at h2
  rw [heq]
  have hc0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) => p 0) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous
  have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) => p 1) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous
  refine IsClosed.union ?_ ?_
  · exact (isClosed_le continuous_const hc0).inter (isClosed_eq (hc0.mul hc1) continuous_const)
  · exact (isClosed_le hc0 continuous_const).inter (isClosed_eq (hc0.neg.mul hc1) continuous_const)

private lemma zero_not_mem_hyperbolaBranches : (0 : EuclideanSpace ℝ (Fin 2)) ∉ hyperbolaBranches := by
  simp [hyperbolaBranches]

private lemma lowerSemicontinuous_g₂ : LowerSemicontinuous g₂ := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  change IsClosed {p : EuclideanSpace ℝ (Fin 2) | g₂ p ≤ c}
  by_cases hc0 : c < 0
  · have : {p : EuclideanSpace ℝ (Fin 2) | g₂ p ≤ c} = ∅ := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have h0 : (0 : EReal) ≤ g₂ p := by unfold g₂; split_ifs <;> simp
      exact hc0.trans_le h0
    rw [this]; exact isClosed_empty
  · push Not at hc0
    by_cases hc1 : c < 1
    · have : {p : EuclideanSpace ℝ (Fin 2) | g₂ p ≤ c} = hyperbolaBranches := by
        ext p; simp only [Set.mem_ofPred_eq]
        unfold g₂
        split_ifs with h1 h2
        · simp [hc0, h1]
        · exact ⟨fun h => absurd (h.trans_lt hc1) (lt_irrefl 1), fun h => (h1 h).elim⟩
        · exact ⟨fun h => absurd (h.trans_lt hc1) (not_lt.mpr le_top), fun h => (h1 h).elim⟩
      rw [this]; exact isClosed_hyperbolaBranches
    · push Not at hc1
      by_cases hctop : c = ⊤
      · subst hctop
        have : {p : EuclideanSpace ℝ (Fin 2) | g₂ p ≤ ⊤} = Set.univ := by ext p; simp
        rw [this]; exact isClosed_univ
      · have : {p : EuclideanSpace ℝ (Fin 2) | g₂ p ≤ c} = hyperbolaBranches ∪ {0} := by
          ext p; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
          unfold g₂
          split_ifs with h1 h2
          · simp [hc0, h1]
          · simp [hc1, h2]
          · refine ⟨fun h => (hctop (top_unique h)).elim, ?_⟩
            rintro (hp | hp)
            · exact (h1 hp).elim
            · exact (h2 hp).elim
        rw [this]
        exact isClosed_hyperbolaBranches.union isClosed_singleton

private lemma convEnv_g₂_axis (y : ℝ) (hy : 0 < y) :
    convEnv g₂ (WithLp.toLp 2 ![0, y]) = 0 := by
  let p_y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, y]
  let p_pos : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / y, y]
  let p_neg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(1 / y), y]
  have hp_pos : p_pos ∈ hyperbolaBranches := by
    refine Or.inl ⟨?_, ?_⟩
    · show (0 : ℝ) < 1 / y
      positivity
    · show (1 / y) * y = 1
      exact one_div_mul_cancel hy.ne'
  have hp_neg : p_neg ∈ hyperbolaBranches := by
    refine Or.inr ⟨?_, ?_⟩
    · show -(1 / y) < (0 : ℝ)
      linarith [show (0 : ℝ) < 1 / y by positivity]
    · show -(-(1 / y)) * y = 1
      rw [neg_neg]
      exact one_div_mul_cancel hy.ne'
  have hmid : (1 / 2 : ℝ) • p_pos + (1 / 2 : ℝ) • p_neg = p_y := by
    ext i
    fin_cases i
    · simp [p_pos, p_neg, p_y]
    · simp [p_pos, p_neg, p_y]; ring
  apply le_antisymm
  · rw [convEnv]
    refine iSup_le fun f => iSup_le fun hf => iSup_le fun hle => ?_
    have h1 : (p_pos, (0 : ℝ)) ∈ {p : EuclideanSpace ℝ (Fin 2) × ℝ | f p.1 ≤ (p.2 : EReal)} := by
      change f p_pos ≤ (0 : EReal)
      calc f p_pos ≤ g₂ p_pos := hle p_pos
        _ = 0 := by simp [g₂, hp_pos]
    have h2 : (p_neg, (0 : ℝ)) ∈ {p : EuclideanSpace ℝ (Fin 2) × ℝ | f p.1 ≤ (p.2 : EReal)} := by
      change f p_neg ≤ (0 : EReal)
      calc f p_neg ≤ g₂ p_neg := hle p_neg
        _ = 0 := by simp [g₂, hp_neg]
    have hcomb := hf h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    change f ((1 / 2 : ℝ) • p_pos + (1 / 2 : ℝ) • p_neg) ≤ (((1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 0 : ℝ) : EReal) at hcomb
    rw [hmid] at hcomb
    simpa using hcomb
  · refine le_convEnv (isConvexEReal_const 0) (fun p => ?_) p_y
    unfold g₂; split_ifs <;> simp

open Classical in
private noncomputable def minorant2D (p : EuclideanSpace ℝ (Fin 2)) : EReal :=
  if 0 < p 1 then 0 else if p = 0 then 1 else ⊤

private lemma isConvexEReal_minorant2D : IsConvexEReal minorant2D := by
  intro ⟨p, r⟩ hr ⟨q, s⟩ hs a b ha hb hab
  have hp_case : 0 < p 1 ∨ p = 0 := by
    by_contra h
    push Not at h
    have : minorant2D p = ⊤ := by simp [minorant2D, not_lt.mpr h.1, h.2]
    exact absurd (show (⊤ : EReal) ≤ (r : EReal) by rwa [← this]) (not_le.mpr (EReal.coe_lt_top r))
  have hq_case : 0 < q 1 ∨ q = 0 := by
    by_contra h
    push Not at h
    have : minorant2D q = ⊤ := by simp [minorant2D, not_lt.mpr h.1, h.2]
    exact absurd (show (⊤ : EReal) ≤ (s : EReal) by rwa [← this]) (not_le.mpr (EReal.coe_lt_top s))
  have hp1 : 0 ≤ p 1 := by rcases hp_case with h | rfl <;> [exact h.le; simp]
  have hq1 : 0 ≤ q 1 := by rcases hq_case with h | rfl <;> [exact h.le; simp]
  have hr0 : 0 ≤ r := by
    have h0 : (0 : EReal) ≤ minorant2D p := by unfold minorant2D; split_ifs <;> simp
    exact EReal.coe_le_coe_iff.mp (h0.trans hr)
  have hs0 : 0 ≤ s := by
    have h0 : (0 : EReal) ≤ minorant2D q := by unfold minorant2D; split_ifs <;> simp
    exact EReal.coe_le_coe_iff.mp (h0.trans hs)
  show minorant2D (a • p + b • q) ≤ ((a * r + b * s : ℝ) : EReal)
  have hcoord : (a • p + b • q) 1 = a * p 1 + b * q 1 := by simp
  by_cases hpos : 0 < (a • p + b • q) 1
  · simp only [minorant2D, if_pos hpos]
    exact EReal.coe_le_coe_iff.mpr (by nlinarith)
  · have hzero : a * p 1 + b * q 1 = 0 := by nlinarith [hcoord]
    have hap : a * p 1 = 0 := by nlinarith
    have hbq : b * q 1 = 0 := by nlinarith
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hs
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1; simpa using hr
      · have hp1_eq : p 1 = 0 := (mul_eq_zero.mp hap).resolve_left ha_pos.ne'
        have hq1_eq : q 1 = 0 := (mul_eq_zero.mp hbq).resolve_left hb_pos.ne'
        have hp0 : p = 0 := hp_case.resolve_left (by linarith)
        have hq0 : q = 0 := hq_case.resolve_left (by linarith)
        subst hp0; subst hq0
        have hr1 : 1 ≤ r := by
          have : (1 : EReal) ≤ (r : EReal) := by simpa [minorant2D] using hr
          exact EReal.coe_le_coe_iff.mp this
        have hs1 : 1 ≤ s := by
          have : (1 : EReal) ≤ (s : EReal) := by simpa [minorant2D] using hs
          exact EReal.coe_le_coe_iff.mp this
        simp only [smul_zero, add_zero, minorant2D, PiLp.zero_apply, lt_irrefl, ↓reduceIte]
        exact EReal.coe_le_coe_iff.mpr (by nlinarith)

private lemma minorant2D_le_g₂ (p : EuclideanSpace ℝ (Fin 2)) : minorant2D p ≤ g₂ p := by
  unfold g₂
  split_ifs with h1 h2
  · have hp1 : 0 < p 1 := by
      rcases h1 with ⟨hx, hxy⟩ | ⟨hx, hxy⟩
      · nlinarith
      · nlinarith
    simp [minorant2D, hp1]
  · subst h2; simp [minorant2D]
  · exact le_top

private lemma part4 :
    LowerSemicontinuous g₂ ∧
    (∀ y : ℝ, 0 < y → convEnv g₂ (WithLp.toLp 2 ![0, y]) = 0) ∧
    convEnv g₂ 0 = 1 ∧
    ¬ LowerSemicontinuous (convEnv g₂) ∧
    lscConvEnv g₂ 0 = 0 ∧ lscConvEnv g₂ 0 < convEnv g₂ 0 := by
  have hval0 : convEnv g₂ 0 = 1 := by
    apply le_antisymm
    · calc convEnv g₂ 0 ≤ g₂ 0 := convEnv_le g₂ 0
        _ = 1 := by simp [g₂, zero_not_mem_hyperbolaBranches]
    · calc (1 : EReal) = minorant2D 0 := by simp [minorant2D]
        _ ≤ convEnv g₂ 0 := le_convEnv isConvexEReal_minorant2D minorant2D_le_g₂ 0
  have hnorm_axis : ∀ y : ℝ, 0 < y → ‖(WithLp.toLp 2 ![0, y] : EuclideanSpace ℝ (Fin 2))‖ = y := by
    intro y hy
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, Real.sqrt_sq hy.le]
  have hnot_lsc : ¬ LowerSemicontinuous (convEnv g₂) := by
    intro hlsc
    have hopen : IsOpen {p : EuclideanSpace ℝ (Fin 2) | (0 : EReal) < convEnv g₂ p} := by
      simpa [Set.preimage, Set.mem_Ioi] using hlsc.isOpen_preimage 0
    have hmem0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
        {p : EuclideanSpace ℝ (Fin 2) | (0 : EReal) < convEnv g₂ p} := by
      simp [hval0]
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hmem0
    have hy : 0 < ε / 2 := by linarith
    have hpt : (WithLp.toLp 2 ![0, ε / 2] : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball 0 ε := by
      rw [Metric.mem_ball, dist_zero_right, hnorm_axis (ε / 2) hy]
      linarith
    have hgt : (0 : EReal) < convEnv g₂ (WithLp.toLp 2 ![0, ε / 2]) := hball hpt
    rw [convEnv_g₂_axis (ε / 2) hy] at hgt
    exact lt_irrefl 0 hgt
  have hlsc0 : lscConvEnv g₂ 0 = 0 := by
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      have hopen : IsOpen {p : EuclideanSpace ℝ (Fin 2) | (0 : EReal) < lscConvEnv g₂ p} := by
        simpa [Set.preimage, Set.mem_Ioi] using
          (lowerSemicontinuous_lscConvEnv g₂).isOpen_preimage 0
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hgt
      have hy : 0 < ε / 2 := by linarith
      have hpt : (WithLp.toLp 2 ![0, ε / 2] : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball 0 ε := by
        rw [Metric.mem_ball, dist_zero_right, hnorm_axis (ε / 2) hy]
        linarith
      have h1 : (0 : EReal) < lscConvEnv g₂ (WithLp.toLp 2 ![0, ε / 2]) := hball hpt
      have h2 := (lscConvEnv_le_convEnv g₂ (WithLp.toLp 2 ![0, ε / 2])).trans_eq
        (convEnv_g₂_axis (ε / 2) hy)
      exact absurd (h1.trans_le h2) (lt_irrefl 0)
    · refine le_lscConvEnv (isConvexEReal_const 0) lowerSemicontinuous_const (fun p => ?_) 0
      unfold g₂; split_ifs <;> simp
  refine ⟨lowerSemicontinuous_g₂, convEnv_g₂_axis, hval0, hnot_lsc, hlsc0, ?_⟩
  rw [hlsc0, hval0]
  exact EReal.coe_lt_coe_iff.mpr (by norm_num)

theorem OMA.solution : type_of% @OMA.S_mo_325850.main :=
  ⟨part1, part2, part3, part4⟩
