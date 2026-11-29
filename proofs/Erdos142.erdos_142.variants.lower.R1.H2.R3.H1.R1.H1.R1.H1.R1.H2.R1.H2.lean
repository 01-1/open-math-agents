import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# From a large `U^s` cube sum to popular derivative directions with large additive energy (step `H2`)

Write `s = t + 3`. For `g : Fin t → ZMod p` let `F_g x = ∏_ω f (x + ω · g)` (`Fg`). Three applications of
`cube_sum_succ` (a lemma of the reduction file this proof imports) peel three directions off the cube and give
`∑_x ∑_h ∏_ω f (x + ω · h) = ∑_g U3 (F_g)` (`cube_split`), where `U3` is the `U^3` cube sum. Each
`U3 (F_g) ≤ p^4` (`U3_le`), so the hypothesis `η p^(s+1) ≤ ∑_g U3 (F_g)` leaves at least `(η/2) p^t`
directions `g` with `U3 (F_g) ≥ (η/2) p^4` (`h2s`). For each of them Gowers' additive-quadruples step
(`h2_main`, my own proof, the same text as in my proof of the sibling step
`...R1.H1.R1.H1.R1.H1.R1.H2`) with `η/2` gives the set `Γ` with the stated constants:
`Γ` is the whole large spectrum of the derivatives of `F_g`, the fibre bound is Parseval, and
`W^4 ≤ p^9 E(Γ)` for `W = ∑_Γ Φ` gives the energy.
-/

namespace E142GowersS

open Finset

section General

lemma sum_rot {ι : Type*} [Fintype ι] (G : ι → ι → ι → ι → ℝ) :
    ∑ x, ∑ h₁, ∑ h₂, ∑ h₃, G x h₁ h₂ h₃ = ∑ h₃, ∑ x, ∑ h₁, ∑ h₂, G x h₁ h₂ h₃ := by
  calc ∑ x, ∑ h₁, ∑ h₂, ∑ h₃, G x h₁ h₂ h₃ = ∑ x, ∑ h₁, ∑ h₃, ∑ h₂, G x h₁ h₂ h₃ :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun h₁ _ => Finset.sum_comm))
    _ = ∑ x, ∑ h₃, ∑ h₁, ∑ h₂, G x h₁ h₂ h₃ :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    _ = ∑ h₃, ∑ x, ∑ h₁, ∑ h₂, G x h₁ h₂ h₃ := Finset.sum_comm

lemma sum_swap4 {ι κ : Type*} (s : Finset ι) (t : Finset κ) (G : ι → ι → κ → κ → ℂ) :
    ∑ u ∈ s, ∑ y ∈ s, ∑ γ ∈ t, ∑ γ' ∈ t, G u y γ γ'
      = ∑ γ ∈ t, ∑ γ' ∈ t, ∑ u ∈ s, ∑ y ∈ s, G u y γ γ' := by
  calc ∑ u ∈ s, ∑ y ∈ s, ∑ γ ∈ t, ∑ γ' ∈ t, G u y γ γ'
      = ∑ u ∈ s, ∑ γ ∈ t, ∑ y ∈ s, ∑ γ' ∈ t, G u y γ γ' :=
        Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
    _ = ∑ γ ∈ t, ∑ u ∈ s, ∑ y ∈ s, ∑ γ' ∈ t, G u y γ γ' := Finset.sum_comm
    _ = ∑ γ ∈ t, ∑ u ∈ s, ∑ γ' ∈ t, ∑ y ∈ s, G u y γ γ' :=
        Finset.sum_congr rfl (fun γ _ => Finset.sum_congr rfl (fun u _ => Finset.sum_comm))
    _ = ∑ γ ∈ t, ∑ γ' ∈ t, ∑ u ∈ s, ∑ y ∈ s, G u y γ γ' :=
        Finset.sum_congr rfl (fun γ _ => Finset.sum_comm)

lemma sum_card_filter_eq {β : Type*} (A : Finset β) (R : β → β → Prop) [DecidableRel R] :
    ∑ v ∈ A, (A.filter (fun a => R a v)).card = ((A ×ˢ A).filter (fun q => R q.1 q.2)).card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_product]
  exact Finset.sum_comm

lemma abs_mul_le_one' {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
  rw [abs_mul]
  exact mul_le_one₀ hx (abs_nonneg _) hy

/-- Cauchy-Schwarz over the differences of a finite set: the energy bounds the sum of `Φ (γ - γ')`. -/
lemma energy_cs {α : Type*} [AddCommGroup α] [Fintype α] [DecidableEq α] (Γ : Finset α)
    (Φ : α → ℝ) :
    (∑ γ ∈ Γ, ∑ γ' ∈ Γ, Φ (γ - γ')) ^ 2 ≤
      ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ)
        * ∑ d : α, Φ d ^ 2 := by
  have h1 : ∑ γ ∈ Γ, ∑ γ' ∈ Γ, Φ (γ - γ')
      = ∑ d : α, (((Γ ×ˢ Γ).filter (fun q => q.1 - q.2 = d)).card : ℝ) * Φ d := by
    rw [← Finset.sum_product' Γ Γ (fun γ γ' => Φ (γ - γ')),
      ← Finset.sum_fiberwise' (Γ ×ˢ Γ) (fun q : α × α => q.1 - q.2) Φ]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  have h2n : ∑ d : α, ((Γ ×ˢ Γ).filter (fun q => q.1 - q.2 = d)).card ^ 2
      ≤ (((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card := by
    have e1 : ∑ d : α, ((Γ ×ˢ Γ).filter (fun q : α × α => q.1 - q.2 = d)).card ^ 2
        = ∑ d : α, ∑ _q ∈ (Γ ×ˢ Γ).filter (fun q : α × α => q.1 - q.2 = d),
            ((Γ ×ˢ Γ).filter (fun q : α × α => q.1 - q.2 = d)).card := by
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [Finset.sum_const, smul_eq_mul, sq]
    have e2 := Finset.sum_fiberwise' (Γ ×ˢ Γ) (fun q : α × α => q.1 - q.2)
      (fun d => ((Γ ×ˢ Γ).filter (fun q : α × α => q.1 - q.2 = d)).card)
    have e3 := sum_card_filter_eq (Γ ×ˢ Γ) (fun q u : α × α => q.1 - q.2 = u.1 - u.2)
    have e4 : (((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter
        (fun w : (α × α) × (α × α) => w.1.1 - w.1.2 = w.2.1 - w.2.2)).card
        ≤ (((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter
          (fun q : (α × α) × (α × α) => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card := by
      refine Finset.card_le_card_of_injOn
        (fun w : (α × α) × (α × α) => ((w.1.1, w.2.2), (w.2.1, w.1.2))) ?_ ?_
      · intro w hw
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
          Finset.mem_product] at hw
        obtain ⟨⟨⟨h11, h12⟩, ⟨h21, h22⟩⟩, hd⟩ := hw
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
          Finset.mem_product]
        exact ⟨⟨⟨h11, h22⟩, ⟨h21, h12⟩⟩, sub_eq_sub_iff_add_eq_add.mp hd⟩
      · intro w _ w' _ h
        have h1 := (Prod.mk.injEq _ _ _ _).mp h
        have h2 := (Prod.mk.injEq _ _ _ _).mp h1.1
        have h3 := (Prod.mk.injEq _ _ _ _).mp h1.2
        exact Prod.ext (Prod.ext h2.1 h3.2) (Prod.ext h3.1 h2.2)
    rw [e1, e2, e3]
    exact e4
  have h2 : ∑ d : α, (((Γ ×ˢ Γ).filter (fun q => q.1 - q.2 = d)).card : ℝ) ^ 2
      ≤ ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
    exact_mod_cast h2n
  rw [h1]
  calc (∑ d : α, (((Γ ×ˢ Γ).filter (fun q => q.1 - q.2 = d)).card : ℝ) * Φ d) ^ 2
      ≤ (∑ d : α, (((Γ ×ˢ Γ).filter (fun q => q.1 - q.2 = d)).card : ℝ) ^ 2)
          * ∑ d : α, Φ d ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ)
          * ∑ d : α, Φ d ^ 2 :=
        mul_le_mul_of_nonneg_right h2 (Finset.sum_nonneg (fun d _ => sq_nonneg _))

end General

section Char

variable {p : ℕ} [Fact p.Prime]

lemma exp_eq_stdAddChar (t : ZMod p) :
    Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ)) = ZMod.stdAddChar t := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

lemma norm_char (t : ZMod p) : ‖(ZMod.stdAddChar t : ℂ)‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

lemma conj_char (t : ZMod p) :
    (starRingEnd ℂ) (ZMod.stdAddChar t : ℂ) = ZMod.stdAddChar (-t) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (norm_char t)]

lemma sum_char (t : ZMod p) :
    ∑ ξ : ZMod p, (ZMod.stdAddChar (t * ξ) : ℂ) = if t = 0 then (p : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (R := ZMod p) (R' := ℂ) t (ZMod.isPrimitive_stdAddChar p)
  rw [ZMod.card] at h
  have h' : ∑ ξ : ZMod p, (ZMod.stdAddChar (t * ξ) : ℂ)
      = ∑ x : ZMod p, (ZMod.stdAddChar (x * t) : ℂ) :=
    Finset.sum_congr rfl (fun ξ _ => by rw [mul_comm])
  rw [h', h]
  split_ifs
  · rfl
  · exact Nat.cast_zero

lemma card_zmod_real : ((Finset.univ : Finset (ZMod p)).card : ℝ) = (p : ℝ) := by
  rw [Finset.card_univ, ZMod.card]

lemma plancherel (c d : ZMod p → ℝ) :
    ∑ ξ : ZMod p, (∑ u : ZMod p, (c u : ℂ) * ZMod.stdAddChar (u * ξ)) *
        (∑ v : ZMod p, (d v : ℂ) * ZMod.stdAddChar (-(v * ξ)))
      = (p : ℂ) * ∑ u : ZMod p, ((c u * d u : ℝ) : ℂ) := by
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.sum_comm]
  have h : ∀ v : ZMod p, ∑ ξ : ZMod p, (c u : ℂ) * ZMod.stdAddChar (u * ξ) *
        ((d v : ℂ) * ZMod.stdAddChar (-(v * ξ)))
      = (c u : ℂ) * (d v : ℂ) * (if u - v = 0 then (p : ℂ) else 0) := by
    intro v
    rw [← sum_char (u - v), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ξ _ => ?_)
    have h3 : (ZMod.stdAddChar (u * ξ) : ℂ) * ZMod.stdAddChar (-(v * ξ))
        = ZMod.stdAddChar ((u - v) * ξ) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    linear_combination (c u : ℂ) * (d v : ℂ) * h3
  simp_rw [h]
  rw [Finset.sum_eq_single u]
  · rw [sub_self, if_pos rfl]
    push_cast
    ring
  · intro v _ hv
    rw [if_neg (sub_ne_zero.mpr (Ne.symm hv)), mul_zero]
  · intro h'
    exact absurd (Finset.mem_univ u) h'

lemma normSq_expand (a : ZMod p → ℝ) (ξ : ZMod p) :
    ((‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 : ℝ) : ℂ)
      = (∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)) *
        (∑ y : ZMod p, (a y : ℂ) * ZMod.stdAddChar (-(y * ξ))) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum]
  congr 1
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, conj_char]

lemma normSq_fourier (a : ZMod p → ℝ) (ξ : ZMod p) :
    ((‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 : ℝ) : ℂ)
      = ∑ u : ZMod p, ((∑ y : ZMod p, a y * a (y + u) : ℝ) : ℂ) * ZMod.stdAddChar (u * ξ) := by
  rw [normSq_expand, Finset.mul_sum]
  have h2 : ∀ y : ZMod p, (∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)) *
        ((a y : ℂ) * ZMod.stdAddChar (-(y * ξ)))
      = ∑ u : ZMod p, ((a y * a (y + u) : ℝ) : ℂ) * ZMod.stdAddChar (u * ξ) := by
    intro y
    rw [Finset.sum_mul]
    refine (Fintype.sum_equiv (Equiv.addLeft y) _ _ (fun u => ?_)).symm
    have h3 : (ZMod.stdAddChar ((y + u) * ξ) : ℂ) * ZMod.stdAddChar (-(y * ξ))
        = ZMod.stdAddChar (u * ξ) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp only [Equiv.coe_addLeft, Complex.ofReal_mul]
    linear_combination (-(a y : ℂ) * (a (y + u) : ℂ)) * h3
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Complex.ofReal_sum, Finset.sum_mul]

lemma parseval (a : ZMod p → ℝ) :
    ∑ ξ : ZMod p, ‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2
      = (p : ℝ) * ∑ y : ZMod p, a y ^ 2 := by
  have h : ((∑ ξ : ZMod p, ‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 : ℝ) : ℂ)
      = (((p : ℝ) * ∑ y : ZMod p, a y ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [normSq_expand]
    rw [plancherel]
    push_cast
    congr 1
    refine Finset.sum_congr rfl (fun u _ => ?_)
    ring
  exact_mod_cast h

lemma fourth_moment (a : ZMod p → ℝ) :
    ∑ ξ : ZMod p, (‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2) ^ 2
      = (p : ℝ) * ∑ u : ZMod p, (∑ y : ZMod p, a y * a (y + u)) ^ 2 := by
  have key : ∀ ξ : ZMod p,
      (((‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2) ^ 2 : ℝ) : ℂ)
      = (∑ u : ZMod p, ((∑ y : ZMod p, a y * a (y + u) : ℝ) : ℂ) * ZMod.stdAddChar (u * ξ)) *
        (∑ v : ZMod p, ((∑ y : ZMod p, a y * a (y + v) : ℝ) : ℂ)
          * ZMod.stdAddChar (-(v * ξ))) := by
    intro ξ
    have h1 := normSq_fourier a ξ
    have h2 : (starRingEnd ℂ)
          ((‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 : ℝ) : ℂ)
        = ∑ v : ZMod p, ((∑ y : ZMod p, a y * a (y + v) : ℝ) : ℂ)
          * ZMod.stdAddChar (-(v * ξ)) := by
      rw [h1, map_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, conj_char]
    rw [Complex.conj_ofReal] at h2
    rw [← h1, ← h2]
    push_cast
    ring
  have h : ((∑ ξ : ZMod p,
        (‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2) ^ 2 : ℝ) : ℂ)
      = (((p : ℝ) * ∑ u : ZMod p, (∑ y : ZMod p, a y * a (y + u)) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [key]
    rw [plancherel]
    push_cast
    congr 1
    refine Finset.sum_congr rfl (fun u _ => ?_)
    ring
  exact_mod_cast h

/-- the squared derivative Fourier coefficient -/
noncomputable def Phi (f : ZMod p → ℝ) (k ξ : ZMod p) : ℝ :=
  ‖∑ x : ZMod p, ((f x * f (x + k) : ℝ) : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2

/-- the four-fold kernel -/
noncomputable def K4 (f : ZMod p → ℝ) (y k u : ZMod p) : ℝ :=
  f y * f (y + k) * (f (y + u) * f (y + u + k))

/-- Gowers' auxiliary sum -/
noncomputable def TT (f : ZMod p → ℝ) (Γ : Finset (ZMod p × ZMod p)) (u y : ZMod p) : ℂ :=
  ∑ γ ∈ Γ, ((f (y + γ.1) * f (y + γ.1 + u) : ℝ) : ℂ) * ZMod.stdAddChar (u * γ.2)

lemma Phi_nonneg (f : ZMod p → ℝ) (k ξ : ZMod p) : 0 ≤ Phi f k ξ := by
  unfold Phi
  positivity

lemma Phi_eq (f : ZMod p → ℝ) (k ξ : ZMod p) :
    ((Phi f k ξ : ℝ) : ℂ)
      = ∑ u : ZMod p, ((∑ y : ZMod p, K4 f y k u : ℝ) : ℂ) * ZMod.stdAddChar (u * ξ) :=
  normSq_fourier (fun x => f x * f (x + k)) ξ

lemma Phi_le (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (k ξ : ZMod p) :
    Phi f k ξ ≤ (p : ℝ) ^ 2 := by
  unfold Phi
  have h : ‖∑ x : ZMod p, ((f x * f (x + k) : ℝ) : ℂ) * ZMod.stdAddChar (x * ξ)‖ ≤ (p : ℝ) := by
    calc ‖∑ x : ZMod p, ((f x * f (x + k) : ℝ) : ℂ) * ZMod.stdAddChar (x * ξ)‖
        ≤ ∑ x : ZMod p, ‖((f x * f (x + k) : ℝ) : ℂ) * ZMod.stdAddChar (x * ξ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _x : ZMod p, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun x _ => ?_)
          rw [norm_mul, norm_char, mul_one, Complex.norm_real, Real.norm_eq_abs]
          exact abs_mul_le_one' (hf x) (hf (x + k))
      _ = (p : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_zmod_real]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

lemma sum_Phi_le (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (k : ZMod p) :
    ∑ ξ : ZMod p, Phi f k ξ ≤ (p : ℝ) ^ 2 := by
  have h' : ∑ ξ : ZMod p, Phi f k ξ = (p : ℝ) * ∑ y : ZMod p, (f y * f (y + k)) ^ 2 :=
    parseval (fun x => f x * f (x + k))
  rw [h', sq]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  calc ∑ y : ZMod p, (f y * f (y + k)) ^ 2 ≤ ∑ _y : ZMod p, (1 : ℝ) := by
        refine Finset.sum_le_sum (fun y _ => ?_)
        have h1 := abs_mul_le_one' (hf y) (hf (y + k))
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) h1
    _ = (p : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_zmod_real]

lemma sum_Phi_sq (f : ZMod p → ℝ) (k : ZMod p) :
    ∑ ξ : ZMod p, Phi f k ξ ^ 2 = (p : ℝ) * ∑ u : ZMod p, (∑ y : ZMod p, K4 f y k u) ^ 2 :=
  fourth_moment (fun x => f x * f (x + k))

lemma sq_sum_K4 (f : ZMod p → ℝ) (k u : ZMod p) :
    (∑ y : ZMod p, K4 f y k u) ^ 2
      = ∑ x : ZMod p, ∑ h₂ : ZMod p, K4 f x k u * K4 f (x + h₂) k u := by
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  exact (Fintype.sum_equiv (Equiv.addLeft x) (fun h₂ => K4 f x k u * K4 f (x + h₂) k u)
    (fun z => K4 f x k u * K4 f z k u) (fun _ => rfl)).symm

lemma u3_eq (f : ZMod p → ℝ) :
    ∑ k : ZMod p, ∑ u : ZMod p, (∑ y : ZMod p, K4 f y k u) ^ 2 =
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
  rw [sum_rot]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp_rw [sq_sum_K4]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun h₁ _ =>
    Finset.sum_congr rfl (fun h₂ _ => ?_)))
  unfold K4
  rw [add_right_comm x h₂ h₁]
  ring

/-- the total fourth moment is `p` times the cube sum -/
lemma sum_all_Phi_sq (f : ZMod p → ℝ) :
    ∑ γ : ZMod p × ZMod p, Phi f γ.1 γ.2 ^ 2 = (p : ℝ) *
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
  rw [Fintype.sum_prod_type, ← u3_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => sum_Phi_sq f k)

lemma sum_all_Phi_le (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∑ γ : ZMod p × ZMod p, Phi f γ.1 γ.2 ≤ (p : ℝ) ^ 3 := by
  rw [Fintype.sum_prod_type]
  calc ∑ k : ZMod p, ∑ ξ : ZMod p, Phi f k ξ ≤ ∑ _k : ZMod p, (p : ℝ) ^ 2 :=
        Finset.sum_le_sum (fun k _ => sum_Phi_le f hf k)
    _ = (p : ℝ) ^ 3 := by
        rw [Finset.sum_const, nsmul_eq_mul, card_zmod_real]
        ring

lemma sum_all_Phi_sq_le (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∑ γ : ZMod p × ZMod p, Phi f γ.1 γ.2 ^ 2 ≤ (p : ℝ) ^ 5 := by
  calc ∑ γ : ZMod p × ZMod p, Phi f γ.1 γ.2 ^ 2
      ≤ ∑ γ : ZMod p × ZMod p, (p : ℝ) ^ 2 * Phi f γ.1 γ.2 := by
        refine Finset.sum_le_sum (fun γ _ => ?_)
        rw [sq]
        exact mul_le_mul_of_nonneg_right (Phi_le f hf γ.1 γ.2) (Phi_nonneg f γ.1 γ.2)
    _ = (p : ℝ) ^ 2 * ∑ γ : ZMod p × ZMod p, Phi f γ.1 γ.2 := by rw [Finset.mul_sum]
    _ ≤ (p : ℝ) ^ 2 * (p : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left (sum_all_Phi_le f hf) (by positivity)
    _ = (p : ℝ) ^ 5 := by ring

lemma W_eq (f : ZMod p → ℝ) (Γ : Finset (ZMod p × ZMod p)) :
    ((∑ γ ∈ Γ, Phi f γ.1 γ.2 : ℝ) : ℂ) =
      ∑ u : ZMod p, ∑ y : ZMod p, ((f y * f (y + u) : ℝ) : ℂ) * TT f Γ u y := by
  rw [Complex.ofReal_sum]
  simp_rw [Phi_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  unfold TT
  simp_rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun γ _ => ?_))
  unfold K4
  rw [add_right_comm y u γ.1]
  push_cast
  ring

lemma W_sq_le (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (Γ : Finset (ZMod p × ZMod p)) :
    (∑ γ ∈ Γ, Phi f γ.1 γ.2) ^ 2
      ≤ (p : ℝ) ^ 2 * ∑ u : ZMod p, ∑ y : ZMod p, ‖TT f Γ u y‖ ^ 2 := by
  have hW0 : 0 ≤ ∑ γ ∈ Γ, Phi f γ.1 γ.2 :=
    Finset.sum_nonneg (fun γ _ => Phi_nonneg f γ.1 γ.2)
  have h1 : ∑ γ ∈ Γ, Phi f γ.1 γ.2 ≤ ∑ u : ZMod p, ∑ y : ZMod p, ‖TT f Γ u y‖ := by
    have h2 : ‖((∑ γ ∈ Γ, Phi f γ.1 γ.2 : ℝ) : ℂ)‖
        ≤ ∑ u : ZMod p, ∑ y : ZMod p, ‖TT f Γ u y‖ := by
      rw [W_eq f Γ]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun u _ => ?_))
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun y _ => ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |f y * f (y + u)| * ‖TT f Γ u y‖ ≤ 1 * ‖TT f Γ u y‖ :=
            mul_le_mul_of_nonneg_right (abs_mul_le_one' (hf y) (hf (y + u))) (norm_nonneg _)
        _ = ‖TT f Γ u y‖ := one_mul _
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hW0] at h2
  have h3 : (∑ u : ZMod p, ∑ y : ZMod p, ‖TT f Γ u y‖) ^ 2
      ≤ (p : ℝ) ^ 2 * ∑ u : ZMod p, ∑ y : ZMod p, ‖TT f Γ u y‖ ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod p × ZMod p)))
      (f := fun q => ‖TT f Γ q.1 q.2‖)
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card, Fintype.sum_prod_type,
      Fintype.sum_prod_type] at hcs
    calc (∑ u : ZMod p, ∑ y : ZMod p, ‖TT f Γ u y‖) ^ 2
        ≤ ((p * p : ℕ) : ℝ) * ∑ u : ZMod p, ∑ y : ZMod p, ‖TT f Γ u y‖ ^ 2 := hcs
      _ = (p : ℝ) ^ 2 * ∑ u : ZMod p, ∑ y : ZMod p, ‖TT f Γ u y‖ ^ 2 := by
          push_cast
          ring
  calc (∑ γ ∈ Γ, Phi f γ.1 γ.2) ^ 2 ≤ (∑ u : ZMod p, ∑ y : ZMod p, ‖TT f Γ u y‖) ^ 2 :=
        pow_le_pow_left₀ hW0 h1 2
    _ ≤ _ := h3

lemma sum_normSq_TT (f : ZMod p → ℝ) (Γ : Finset (ZMod p × ZMod p)) :
    ∑ u : ZMod p, ∑ y : ZMod p, ‖TT f Γ u y‖ ^ 2
      = ∑ γ ∈ Γ, ∑ γ' ∈ Γ, Phi f (γ.1 - γ'.1) (γ.2 - γ'.2) := by
  have hT : ∀ u y : ZMod p, ((‖TT f Γ u y‖ ^ 2 : ℝ) : ℂ) =
      ∑ γ ∈ Γ, ∑ γ' ∈ Γ,
        ((f (y + γ.1) * f (y + γ.1 + u) * (f (y + γ'.1) * f (y + γ'.1 + u)) : ℝ) : ℂ)
          * ZMod.stdAddChar (u * (γ.2 - γ'.2)) := by
    intro u y
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    unfold TT
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun γ _ => Finset.sum_congr rfl (fun γ' _ => ?_))
    rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, conj_char]
    have h3 : (ZMod.stdAddChar (u * γ.2) : ℂ) * ZMod.stdAddChar (-(u * γ'.2))
        = ZMod.stdAddChar (u * (γ.2 - γ'.2)) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    push_cast
    linear_combination ((f (y + γ.1) : ℂ) * (f (y + γ.1 + u) : ℂ) *
      ((f (y + γ'.1) : ℂ) * (f (y + γ'.1 + u) : ℂ))) * h3
  have h : ((∑ u : ZMod p, ∑ y : ZMod p, ‖TT f Γ u y‖ ^ 2 : ℝ) : ℂ)
      = ((∑ γ ∈ Γ, ∑ γ' ∈ Γ, Phi f (γ.1 - γ'.1) (γ.2 - γ'.2) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sum]
    simp_rw [hT, Phi_eq]
    rw [sum_swap4]
    refine Finset.sum_congr rfl (fun γ _ => Finset.sum_congr rfl (fun γ' _ =>
      Finset.sum_congr rfl (fun u _ => ?_)))
    rw [← Finset.sum_mul, ← Complex.ofReal_sum]
    congr 2
    refine Fintype.sum_equiv (Equiv.addRight γ'.1) _ _ (fun y => ?_)
    have e1 : y + γ'.1 + (γ.1 - γ'.1) = y + γ.1 := by ring
    have e2 : y + γ'.1 + u + (γ.1 - γ'.1) = y + γ.1 + u := by ring
    simp only [Equiv.coe_addRight, K4]
    rw [e1, e2]
    ring
  exact_mod_cast h

/-- Gowers: the fourth power of the spectral mass is at most `p^9` times the additive energy. -/
lemma gowers_energy (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (Γ : Finset (ZMod p × ZMod p)) :
    (∑ γ ∈ Γ, Phi f γ.1 γ.2) ^ 4 ≤ (p : ℝ) ^ 9 *
      ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
  have h1 := W_sq_le f hf Γ
  rw [sum_normSq_TT] at h1
  have h2 := energy_cs Γ (fun d : ZMod p × ZMod p => Phi f d.1 d.2)
  have h3 := sum_all_Phi_sq_le f hf
  have hS0 : 0 ≤ ∑ γ ∈ Γ, ∑ γ' ∈ Γ, Phi f (γ.1 - γ'.1) (γ.2 - γ'.2) :=
    Finset.sum_nonneg (fun γ _ => Finset.sum_nonneg (fun γ' _ => Phi_nonneg f _ _))
  have hE0 : (0 : ℝ) ≤
      ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) :=
    Nat.cast_nonneg _
  have h2' : (∑ γ ∈ Γ, ∑ γ' ∈ Γ, Phi f (γ.1 - γ'.1) (γ.2 - γ'.2)) ^ 2 ≤
      ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ)
        * (p : ℝ) ^ 5 :=
    le_trans h2 (mul_le_mul_of_nonneg_left h3 hE0)
  calc (∑ γ ∈ Γ, Phi f γ.1 γ.2) ^ 4 = ((∑ γ ∈ Γ, Phi f γ.1 γ.2) ^ 2) ^ 2 := by ring
    _ ≤ ((p : ℝ) ^ 2 * ∑ γ ∈ Γ, ∑ γ' ∈ Γ, Phi f (γ.1 - γ'.1) (γ.2 - γ'.2)) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (p : ℝ) ^ 4 * (∑ γ ∈ Γ, ∑ γ' ∈ Γ, Phi f (γ.1 - γ'.1) (γ.2 - γ'.2)) ^ 2 := by ring
    _ ≤ (p : ℝ) ^ 4 *
        (((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ)
          * (p : ℝ) ^ 5) := mul_le_mul_of_nonneg_left h2' (by positivity)
    _ = _ := by ring

theorem h2_main (f : ZMod p → ℝ) (η : ℝ) (hf : ∀ x, |f x| ≤ 1) (hη : 0 < η)
    (hU : η * (p : ℝ) ^ 4 ≤
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) :
    ∃ Γ : Finset (ZMod p × ZMod p),
      (∀ u ∈ Γ, (η / 2) * (p : ℝ) ^ 2 ≤ Phi f u.1 u.2) ∧
      (∀ h : ZMod p, ((Γ.filter (fun u => u.1 = h)).card : ℝ) ≤ 2 / η) ∧
      (η / 2) * (p : ℝ) ≤ (Γ.card : ℝ) ∧
      (η ^ 4 / 16) * (p : ℝ) ^ 3 ≤
        ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter
          (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Finset (ZMod p × ZMod p), Γ = Finset.univ.filter
      (fun γ : ZMod p × ZMod p => η / 2 * (p : ℝ) ^ 2 ≤ Phi f γ.1 γ.2) := ⟨_, rfl⟩
  have hmem : ∀ γ : ZMod p × ZMod p, γ ∈ Γ ↔ η / 2 * (p : ℝ) ^ 2 ≤ Phi f γ.1 γ.2 := by
    intro γ
    rw [hΓ, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  -- total fourth moment
  have hS2 : η * (p : ℝ) ^ 5 ≤ ∑ γ : ZMod p × ZMod p, Phi f γ.1 γ.2 ^ 2 := by
    rw [sum_all_Phi_sq]
    calc η * (p : ℝ) ^ 5 = (p : ℝ) * (η * (p : ℝ) ^ 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hU hp.le
  have hS1 := sum_all_Phi_le f hf
  -- split into the large spectrum and its complement
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod p × ZMod p))
    (fun γ : ZMod p × ZMod p => η / 2 * (p : ℝ) ^ 2 ≤ Phi f γ.1 γ.2)
    (fun γ => Phi f γ.1 γ.2 ^ 2)
  rw [← hΓ] at hsplit
  have hsmall : ∑ γ ∈ (Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun γ : ZMod p × ZMod p => ¬ η / 2 * (p : ℝ) ^ 2 ≤ Phi f γ.1 γ.2), Phi f γ.1 γ.2 ^ 2
      ≤ η / 2 * (p : ℝ) ^ 5 := by
    calc ∑ γ ∈ (Finset.univ : Finset (ZMod p × ZMod p)).filter
          (fun γ : ZMod p × ZMod p => ¬ η / 2 * (p : ℝ) ^ 2 ≤ Phi f γ.1 γ.2), Phi f γ.1 γ.2 ^ 2
        ≤ ∑ γ ∈ (Finset.univ : Finset (ZMod p × ZMod p)).filter
          (fun γ : ZMod p × ZMod p => ¬ η / 2 * (p : ℝ) ^ 2 ≤ Phi f γ.1 γ.2),
            η / 2 * (p : ℝ) ^ 2 * Phi f γ.1 γ.2 := by
          refine Finset.sum_le_sum (fun γ hγ => ?_)
          rw [sq]
          exact mul_le_mul_of_nonneg_right (not_le.mp (Finset.mem_filter.mp hγ).2).le
            (Phi_nonneg f γ.1 γ.2)
      _ ≤ ∑ γ : ZMod p × ZMod p, η / 2 * (p : ℝ) ^ 2 * Phi f γ.1 γ.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun γ _ _ => mul_nonneg (by positivity) (Phi_nonneg f γ.1 γ.2))
      _ = η / 2 * (p : ℝ) ^ 2 * ∑ γ : ZMod p × ZMod p, Phi f γ.1 γ.2 := by
          rw [Finset.mul_sum]
      _ ≤ η / 2 * (p : ℝ) ^ 2 * (p : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hS1 (by positivity)
      _ = η / 2 * (p : ℝ) ^ 5 := by ring
  have hbig : η / 2 * (p : ℝ) ^ 5 ≤ ∑ γ ∈ Γ, Phi f γ.1 γ.2 ^ 2 := by linarith
  -- spectral mass and size of Γ
  have hW : η / 2 * (p : ℝ) ^ 3 ≤ ∑ γ ∈ Γ, Phi f γ.1 γ.2 := by
    have h1 : ∑ γ ∈ Γ, Phi f γ.1 γ.2 ^ 2 ≤ (p : ℝ) ^ 2 * ∑ γ ∈ Γ, Phi f γ.1 γ.2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun γ _ => ?_)
      rw [sq]
      exact mul_le_mul_of_nonneg_right (Phi_le f hf γ.1 γ.2) (Phi_nonneg f γ.1 γ.2)
    have h2 : (p : ℝ) ^ 2 * (η / 2 * (p : ℝ) ^ 3) ≤ (p : ℝ) ^ 2 * ∑ γ ∈ Γ, Phi f γ.1 γ.2 := by
      calc (p : ℝ) ^ 2 * (η / 2 * (p : ℝ) ^ 3) = η / 2 * (p : ℝ) ^ 5 := by ring
        _ ≤ _ := hbig.trans h1
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hcard : η / 2 * (p : ℝ) ≤ (Γ.card : ℝ) := by
    have h1 : ∑ γ ∈ Γ, Phi f γ.1 γ.2 ^ 2 ≤ (Γ.card : ℝ) * (p : ℝ) ^ 4 := by
      calc ∑ γ ∈ Γ, Phi f γ.1 γ.2 ^ 2 ≤ ∑ _γ ∈ Γ, (p : ℝ) ^ 4 := by
            refine Finset.sum_le_sum (fun γ _ => ?_)
            calc Phi f γ.1 γ.2 ^ 2 ≤ ((p : ℝ) ^ 2) ^ 2 :=
                  pow_le_pow_left₀ (Phi_nonneg f γ.1 γ.2) (Phi_le f hf γ.1 γ.2) 2
              _ = (p : ℝ) ^ 4 := by ring
        _ = (Γ.card : ℝ) * (p : ℝ) ^ 4 := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : (η / 2 * (p : ℝ)) * (p : ℝ) ^ 4 ≤ (Γ.card : ℝ) * (p : ℝ) ^ 4 := by
      calc (η / 2 * (p : ℝ)) * (p : ℝ) ^ 4 = η / 2 * (p : ℝ) ^ 5 := by ring
        _ ≤ _ := hbig.trans h1
    exact le_of_mul_le_mul_right h2 (by positivity)
  refine ⟨Γ, fun u hu => (hmem u).mp hu, ?_, hcard, ?_⟩
  · -- at most 2/η points in each fibre
    intro h
    have hinj : ∀ u ∈ Γ.filter (fun u : ZMod p × ZMod p => u.1 = h),
        ∀ v ∈ Γ.filter (fun u : ZMod p × ZMod p => u.1 = h), u.2 = v.2 → u = v := by
      intro u hu v hv huv
      exact Prod.ext ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm) huv
    have h1 : ((Γ.filter (fun u : ZMod p × ZMod p => u.1 = h)).card : ℝ)
        * (η / 2 * (p : ℝ) ^ 2) ≤ (p : ℝ) ^ 2 := by
      calc ((Γ.filter (fun u : ZMod p × ZMod p => u.1 = h)).card : ℝ) * (η / 2 * (p : ℝ) ^ 2)
          = ∑ _u ∈ Γ.filter (fun u : ZMod p × ZMod p => u.1 = h), η / 2 * (p : ℝ) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ Γ.filter (fun u : ZMod p × ZMod p => u.1 = h), Phi f h u.2 := by
            refine Finset.sum_le_sum (fun u hu => ?_)
            have hu' := Finset.mem_filter.mp hu
            have h3 := (hmem u).mp hu'.1
            rw [hu'.2] at h3
            exact h3
        _ = ∑ ξ ∈ (Γ.filter (fun u : ZMod p × ZMod p => u.1 = h)).image Prod.snd,
              Phi f h ξ := (Finset.sum_image hinj).symm
        _ ≤ ∑ ξ : ZMod p, Phi f h ξ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun ξ _ _ => Phi_nonneg f h ξ)
        _ ≤ (p : ℝ) ^ 2 := sum_Phi_le f hf h
    rw [le_div_iff₀ hη]
    have h2 : (((Γ.filter (fun u : ZMod p × ZMod p => u.1 = h)).card : ℝ) * η) * (p : ℝ) ^ 2
        ≤ 2 * (p : ℝ) ^ 2 := by
      calc (((Γ.filter (fun u : ZMod p × ZMod p => u.1 = h)).card : ℝ) * η) * (p : ℝ) ^ 2
          = 2 * (((Γ.filter (fun u : ZMod p × ZMod p => u.1 = h)).card : ℝ)
              * (η / 2 * (p : ℝ) ^ 2)) := by ring
        _ ≤ 2 * (p : ℝ) ^ 2 := by linarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  · -- additive energy
    have hG := gowers_energy f hf Γ
    have hW4 : (η / 2 * (p : ℝ) ^ 3) ^ 4 ≤ (∑ γ ∈ Γ, Phi f γ.1 γ.2) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hW 4
    have h1 : (p : ℝ) ^ 9 * (η ^ 4 / 16 * (p : ℝ) ^ 3) ≤ (p : ℝ) ^ 9 *
        ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter
          (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
      calc (p : ℝ) ^ 9 * (η ^ 4 / 16 * (p : ℝ) ^ 3) = (η / 2 * (p : ℝ) ^ 3) ^ 4 := by ring
        _ ≤ _ := hW4.trans hG
    exact le_of_mul_le_mul_left h1 (by positivity)

end Char

section Popular

variable {p : ℕ} [Fact p.Prime]

/-- The multiplicative derivative of `f` in the directions `g`. -/
noncomputable def Fg (f : ZMod p → ℝ) (t : ℕ) (g : Fin t → ZMod p) (x : ZMod p) : ℝ :=
  ∏ ω : Fin t → Bool, f (x + ∑ r : Fin t, if ω r then g r else 0)

/-- The `U^3` cube sum in the form used by `h2_main`. -/
noncomputable def U3 (F : ZMod p → ℝ) : ℝ :=
  ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
    F x * F (x + h₁) * F (x + h₂) * F (x + h₁ + h₂) *
    F (x + h₃) * F (x + h₁ + h₃) * F (x + h₂ + h₃) * F (x + h₁ + h₂ + h₃)

lemma abs_prod_le_one {ι : Type*} (s : Finset ι) (φ : ι → ℝ) (h : ∀ i, |φ i| ≤ 1) :
    |∏ i ∈ s, φ i| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one (fun i _ => abs_nonneg _) (fun i _ => h i)

lemma Fg_le (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (t : ℕ) (g : Fin t → ZMod p) (x : ZMod p) :
    |Fg f t g x| ≤ 1 := abs_prod_le_one _ _ (fun _ => hf _)

lemma U3_le (F : ZMod p → ℝ) (hF : ∀ x, |F x| ≤ 1) : U3 F ≤ (p : ℝ) ^ 4 := by
  have hterm : ∀ x h₁ h₂ h₃ : ZMod p,
      F x * F (x + h₁) * F (x + h₂) * F (x + h₁ + h₂) *
      F (x + h₃) * F (x + h₁ + h₃) * F (x + h₂ + h₃) * F (x + h₁ + h₂ + h₃) ≤ 1 := by
    intro x h₁ h₂ h₃
    refine le_trans (le_abs_self _) ?_
    exact abs_mul_le_one' (abs_mul_le_one' (abs_mul_le_one' (abs_mul_le_one' (abs_mul_le_one'
      (abs_mul_le_one' (abs_mul_le_one' (hF _) (hF _)) (hF _)) (hF _)) (hF _)) (hF _)) (hF _))
      (hF _)
  unfold U3
  calc ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        F x * F (x + h₁) * F (x + h₂) * F (x + h₁ + h₂) *
        F (x + h₃) * F (x + h₁ + h₃) * F (x + h₂ + h₃) * F (x + h₁ + h₂ + h₃)
      ≤ ∑ _x : ZMod p, ∑ _h₁ : ZMod p, ∑ _h₂ : ZMod p, ∑ _h₃ : ZMod p, (1 : ℝ) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun h₁ _ => Finset.sum_le_sum fun h₂ _ =>
          Finset.sum_le_sum fun h₃ _ => hterm x h₁ h₂ h₃
    _ = (p : ℝ) ^ 4 := by
        simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
        ring

lemma eight_rearr {G : Type*} [AddCommGroup G] (f : G → ℝ) (x S a b c : G) :
    (f (x + S) * f (x + S + a) * (f (x + S + b) * f (x + S + b + a))) *
      (f (x + S + c) * f (x + S + c + a) * (f (x + S + c + b) * f (x + S + c + b + a))) =
    f (x + S) * f (x + a + S) * f (x + b + S) * f (x + a + b + S) * f (x + c + S) *
      f (x + a + c + S) * f (x + b + c + S) * f (x + a + b + c + S) := by
  rw [show x + S + c + b + a = x + a + b + c + S by abel,
    show x + S + c + b = x + b + c + S by abel,
    show x + S + c + a = x + a + c + S by abel, show x + S + c = x + c + S by abel,
    show x + S + b + a = x + a + b + S by abel, show x + S + b = x + b + S by abel,
    show x + S + a = x + a + S by abel]
  ring

/-- Three applications of the reduction file's `cube_sum_succ`: peel three directions off the cube. -/
lemma split3 {G : Type*} [AddCommGroup G] [Fintype G] (t : ℕ) (f : G → ℝ) (x : G) :
    ∑ h : Fin (t + 3) → G, ∏ ω : Fin (t + 3) → Bool,
      f (x + ∑ j : Fin (t + 3), if ω j then h j else 0) =
    ∑ a : G, ∑ b : G, ∑ c : G, ∑ g : Fin t → G, ∏ ω : Fin t → Bool,
      ((f (x + ∑ j : Fin t, if ω j then g j else 0) *
          f (x + (∑ j : Fin t, if ω j then g j else 0) + a) *
        (f (x + (∑ j : Fin t, if ω j then g j else 0) + b) *
          f (x + (∑ j : Fin t, if ω j then g j else 0) + b + a))) *
       (f (x + (∑ j : Fin t, if ω j then g j else 0) + c) *
          f (x + (∑ j : Fin t, if ω j then g j else 0) + c + a) *
        (f (x + (∑ j : Fin t, if ω j then g j else 0) + c + b) *
          f (x + (∑ j : Fin t, if ω j then g j else 0) + c + b + a)))) := by
  refine (OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R1_H2_R1.cube_sum_succ (t + 2) f x).symm.trans (Finset.sum_congr rfl fun a _ => ?_)
  refine (OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R1_H2_R1.cube_sum_succ (t + 1) (fun y => f y * f (y + a)) x).symm.trans
    (Finset.sum_congr rfl fun b _ => ?_)
  exact (OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R1_H2_R1.cube_sum_succ t
    (fun y => f y * f (y + a) * (f (y + b) * f (y + b + a))) x).symm

lemma sum_comm5 {α β : Type*} [Fintype α] [Fintype β] (T : α → α → α → α → β → ℝ) :
    ∑ x, ∑ a, ∑ b, ∑ c, ∑ g, T x a b c g = ∑ g, ∑ x, ∑ a, ∑ b, ∑ c, T x a b c g := by
  calc ∑ x, ∑ a, ∑ b, ∑ c, ∑ g, T x a b c g
      = ∑ x, ∑ a, ∑ b, ∑ g, ∑ c, T x a b c g :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ x, ∑ a, ∑ g, ∑ b, ∑ c, T x a b c g :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ x, ∑ g, ∑ a, ∑ b, ∑ c, T x a b c g :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ g, ∑ x, ∑ a, ∑ b, ∑ c, T x a b c g := Finset.sum_comm

/-- The `U^(t+3)` cube sum of `f` is the sum over `g` of the `U^3` cube sums of the derivatives. -/
lemma cube_split (t : ℕ) (f : ZMod p → ℝ) :
    ∑ x : ZMod p, ∑ h : Fin (t + 3) → ZMod p, ∏ ω : Fin (t + 3) → Bool,
      f (x + ∑ r : Fin (t + 3), if ω r then h r else 0) =
    ∑ g : Fin t → ZMod p, U3 (Fg f t g) := by
  unfold U3 Fg
  refine Eq.trans ?_ (sum_comm5 _)
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [split3 t f x]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun g _ => ?_
  simp only [eight_rearr, Finset.prod_mul_distrib]

theorem h2s (t : ℕ) (f : ZMod p → ℝ) (η : ℝ) (hf : ∀ x, |f x| ≤ 1) (hη : 0 < η)
    (hU : η * (p : ℝ) ^ (t + 3 + 1) ≤
      ∑ x : ZMod p, ∑ h : Fin (t + 3) → ZMod p, ∏ ω : Fin (t + 3) → Bool,
        f (x + ∑ r : Fin (t + 3), if ω r then h r else 0)) :
    ∃ H : Finset (Fin t → ZMod p), (η / 2) * (p : ℝ) ^ t ≤ (H.card : ℝ) ∧
      ∀ g ∈ H, ∃ Γ : Finset (ZMod p × ZMod p),
        (∀ u ∈ Γ, (η / 4) * (p : ℝ) ^ 2 ≤ Phi (Fg f t g) u.1 u.2) ∧
        (∀ h : ZMod p, ((Γ.filter (fun u => u.1 = h)).card : ℝ) ≤ 4 / η) ∧
        (η / 4) * (p : ℝ) ≤ (Γ.card : ℝ) ∧
        ((η / 2) ^ 4 / 16) * (p : ℝ) ^ 3 ≤
          ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter
            (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
  classical
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [cube_split t f] at hU
  have hUle : ∀ g : Fin t → ZMod p, U3 (Fg f t g) ≤ (p : ℝ) ^ 4 :=
    fun g => U3_le _ (Fg_le f hf t g)
  obtain ⟨H, hH⟩ : ∃ H : Finset (Fin t → ZMod p), H = Finset.univ.filter
      (fun g : Fin t → ZMod p => η / 2 * (p : ℝ) ^ 4 ≤ U3 (Fg f t g)) := ⟨_, rfl⟩
  have hcard : ((Finset.univ : Finset (Fin t → ZMod p)).card : ℝ) = (p : ℝ) ^ t := by
    simp [ZMod.card]
  have hsum : ∑ g : Fin t → ZMod p, U3 (Fg f t g) ≤
      (H.card : ℝ) * (p : ℝ) ^ 4 + (p : ℝ) ^ t * (η / 2 * (p : ℝ) ^ 4) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun g : Fin t → ZMod p => η / 2 * (p : ℝ) ^ 4 ≤ U3 (Fg f t g))]
    have h1 : ∑ g ∈ Finset.univ.filter
        (fun g : Fin t → ZMod p => η / 2 * (p : ℝ) ^ 4 ≤ U3 (Fg f t g)), U3 (Fg f t g) ≤
        (H.card : ℝ) * (p : ℝ) ^ 4 := by
      rw [← hH]
      calc ∑ g ∈ H, U3 (Fg f t g) ≤ ∑ _g ∈ H, (p : ℝ) ^ 4 :=
            Finset.sum_le_sum fun g _ => hUle g
        _ = (H.card : ℝ) * (p : ℝ) ^ 4 := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ g ∈ Finset.univ.filter
        (fun g : Fin t → ZMod p => ¬ η / 2 * (p : ℝ) ^ 4 ≤ U3 (Fg f t g)), U3 (Fg f t g) ≤
        (p : ℝ) ^ t * (η / 2 * (p : ℝ) ^ 4) := by
      calc ∑ g ∈ Finset.univ.filter
            (fun g : Fin t → ZMod p => ¬ η / 2 * (p : ℝ) ^ 4 ≤ U3 (Fg f t g)), U3 (Fg f t g)
          ≤ ∑ _g ∈ Finset.univ.filter
            (fun g : Fin t → ZMod p => ¬ η / 2 * (p : ℝ) ^ 4 ≤ U3 (Fg f t g)),
              (η / 2 * (p : ℝ) ^ 4) := by
            refine Finset.sum_le_sum fun g hg => ?_
            rw [Finset.mem_filter] at hg
            exact (not_le.mp hg.2).le
        _ ≤ ∑ _g : Fin t → ZMod p, (η / 2 * (p : ℝ) ^ 4) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by positivity)
        _ = (p : ℝ) ^ t * (η / 2 * (p : ℝ) ^ 4) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
    linarith
  have hHcard : η / 2 * (p : ℝ) ^ t ≤ (H.card : ℝ) := by
    have h4 : (0 : ℝ) < (p : ℝ) ^ 4 := by positivity
    have e : η * (p : ℝ) ^ (t + 3 + 1) = η * (p : ℝ) ^ t * (p : ℝ) ^ 4 := by ring
    rw [e] at hU
    have h5 : η / 2 * (p : ℝ) ^ t * (p : ℝ) ^ 4 ≤ (H.card : ℝ) * (p : ℝ) ^ 4 := by
      have e2 : (p : ℝ) ^ t * (η / 2 * (p : ℝ) ^ 4) = η * (p : ℝ) ^ t * (p : ℝ) ^ 4 / 2 := by ring
      have e3 : η / 2 * (p : ℝ) ^ t * (p : ℝ) ^ 4 = η * (p : ℝ) ^ t * (p : ℝ) ^ 4 / 2 := by ring
      rw [e2] at hsum
      rw [e3]
      linarith
    exact le_of_mul_le_mul_right h5 h4
  refine ⟨H, hHcard, fun g hg => ?_⟩
  have hg' : η / 2 * (p : ℝ) ^ 4 ≤ U3 (Fg f t g) := by
    rw [hH, Finset.mem_filter] at hg
    exact hg.2
  obtain ⟨Γ, h1, h2, h3, h4⟩ := h2_main (Fg f t g) (η / 2) (Fg_le f hf t g) (by positivity) hg'
  have e1 : η / 2 / 2 = η / 4 := by ring
  have e2 : 2 / (η / 2) = 4 / η := by
    rw [div_div_eq_mul_div]
    norm_num
  rw [e1] at h1 h3
  rw [e2] at h2
  exact ⟨Γ, h1, h2, h3, h4⟩

end Popular

end E142GowersS

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro s hs p _ f η hf hη hU
  obtain ⟨t, ht⟩ : ∃ t, s - 3 = t := ⟨_, rfl⟩
  have hs' : s = t + 3 := by omega
  rw [ht]
  subst hs'
  obtain ⟨H, hH, hall⟩ := E142GowersS.h2s t f η hf hη hU
  refine ⟨H, hH, ?_⟩
  intro h' hh' F
  obtain ⟨Γ, h1, h2, h3, h4⟩ := hall h' hh'
  refine ⟨Γ, ?_, h2, h3, h4⟩
  intro u hu
  have h5 := h1 u hu
  unfold E142GowersS.Phi at h5
  simp_rw [E142GowersS.exp_eq_stdAddChar]
  exact h5
