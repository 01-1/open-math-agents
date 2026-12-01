import OMAStatements.S_mo_375597
import Mathlib

namespace OMA.P375597

open IncidenceAlgebra Finset

/-- The four elements of the butterfly poset. -/
inductive Bf
  | x
  | y
  | z
  | w
  deriving DecidableEq

instance : Fintype Bf := ⟨{Bf.x, Bf.y, Bf.z, Bf.w}, fun a => by cases a <;> simp⟩

/-- The order of the butterfly: `x, y < z, w`. -/
def leB : Bf → Bf → Bool
  | .x, .x => true
  | .y, .y => true
  | .z, .z => true
  | .w, .w => true
  | .x, .z => true
  | .x, .w => true
  | .y, .z => true
  | .y, .w => true
  | _, _ => false

instance : PartialOrder Bf where
  le a b := leB a b = true
  le_refl a := by cases a <;> rfl
  le_trans a b c := by cases a <;> cases b <;> cases c <;> decide
  le_antisymm a b := by cases a <;> cases b <;> decide

instance decLE : DecidableRel (fun a b : Bf => a ≤ b) := fun a b =>
  inferInstanceAs (Decidable (leB a b = true))

instance decLT : DecidableRel (fun a b : Bf => a < b) := fun a b =>
  inferInstanceAs (Decidable (a ≤ b ∧ ¬ b ≤ a))

instance : LocallyFiniteOrder Bf := Fintype.toLocallyFiniteOrder

lemma conn : OMA.S_mo_375597.PosetConnected Bf := by
  have h : ∀ a : Bf, Relation.ReflTransGen (fun s t : Bf => s ≤ t ∨ t ≤ s) a Bf.x := by
    intro a
    cases a
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail
        (Relation.ReflTransGen.single (Or.inl (show Bf.y ≤ Bf.z by decide)))
        (Or.inr (show Bf.x ≤ Bf.z by decide))
    · exact Relation.ReflTransGen.single (Or.inr (show Bf.x ≤ Bf.z by decide))
    · exact Relation.ReflTransGen.single (Or.inr (show Bf.x ≤ Bf.w by decide))
  have h' : ∀ a : Bf, Relation.ReflTransGen (fun s t : Bf => s ≤ t ∨ t ≤ s) Bf.x a := by
    intro a
    cases a
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail
        (Relation.ReflTransGen.single (Or.inl (show Bf.x ≤ Bf.z by decide)))
        (Or.inr (show Bf.y ≤ Bf.z by decide))
    · exact Relation.ReflTransGen.single (Or.inl (show Bf.x ≤ Bf.z by decide))
    · exact Relation.ReflTransGen.single (Or.inl (show Bf.x ≤ Bf.w by decide))
  intro a b
  exact (h a).trans (h' b)

section General

variable {K X : Type} [Field K] [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]

/-- Scaling every entry by a multiplicative weight `σ`. -/
def scale (σ : X → X → K) (h1 : ∀ a, σ a a = 1)
    (hm : ∀ a t b, a ≤ t → t ≤ b → σ a b = σ a t * σ t b) :
    IncidenceAlgebra K X →ₐ[K] IncidenceAlgebra K X where
  toFun f := ⟨fun a b => σ a b * f a b, fun a b hab => by
    simp [apply_eq_zero_of_not_le hab]⟩
  map_one' := by
    ext a b _
    simp only [coe_mk, one_apply]
    split_ifs with h
    · subst h; simp [h1]
    · simp
  map_mul' f g := by
    ext a b _
    simp only [coe_mk, mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_Icc] at ht
    rw [hm a t b ht.1 ht.2]
    ring
  map_zero' := by
    ext a b _
    simp
  map_add' f g := by
    ext a b _
    simp [mul_add]
  commutes' r := by
    ext a b _
    change σ a b * (algebraMap K K r • (1 : IncidenceAlgebra K X)) a b =
      (algebraMap K K r • (1 : IncidenceAlgebra K X)) a b
    simp only [constSMul_apply, one_apply, smul_eq_mul]
    split_ifs with h
    · subst h; simp [h1]
    · simp

lemma scale_apply (σ : X → X → K) (h1 : ∀ a, σ a a = 1)
    (hm : ∀ a t b, a ≤ t → t ≤ b → σ a b = σ a t * σ t b) (f : IncidenceAlgebra K X)
    (a b : X) : scale σ h1 hm f a b = σ a b * f a b := rfl

/-- The automorphism given by a nowhere vanishing multiplicative weight. -/
def scaleEquiv (σ : X → X → K) (h0 : ∀ a b, σ a b ≠ 0) (h1 : ∀ a, σ a a = 1)
    (hm : ∀ a t b, a ≤ t → t ≤ b → σ a b = σ a t * σ t b) :
    IncidenceAlgebra K X ≃ₐ[K] IncidenceAlgebra K X :=
  AlgEquiv.ofAlgHom (scale σ h1 hm)
    (scale (fun a b => (σ a b)⁻¹) (fun a => by simp [h1])
      (fun a t b hat htb => by rw [hm a t b hat htb, mul_inv]))
    (by
      ext f a b _
      simp only [AlgHom.comp_apply, AlgHom.id_apply, scale_apply]
      rw [← mul_assoc, mul_inv_cancel₀ (h0 a b), one_mul])
    (by
      ext f a b _
      simp only [AlgHom.comp_apply, AlgHom.id_apply, scale_apply]
      rw [← mul_assoc, inv_mul_cancel₀ (h0 a b), one_mul])

/-- The element with a single entry `1` at `(a, b)`. -/
def single (a b : X) (hab : a ≤ b) : IncidenceAlgebra K X :=
  ⟨fun s t => if s = a ∧ t = b then 1 else 0, fun s t hst => by
    rw [if_neg]
    rintro ⟨rfl, rfl⟩
    exact hst hab⟩

lemma mul_right_single (g u : IncidenceAlgebra K X) (a b : X) (hab : a ≤ b)
    (hg : ∀ t, t ≠ b → g a t = 0) : (g * u) a b = g a b * u b b := by
  rw [mul_apply, Finset.sum_eq_single b]
  · intro t _ htb
    rw [hg t htb, zero_mul]
  · intro hb
    exact absurd (Finset.mem_Icc.2 ⟨hab, le_rfl⟩) hb

lemma mul_left_single (u f : IncidenceAlgebra K X) (a b : X) (hab : a ≤ b)
    (hf : ∀ t, t ≠ a → f t b = 0) : (u * f) a b = u a a * f a b := by
  rw [mul_apply, Finset.sum_eq_single a]
  · intro t _ hta
    rw [hf t hta, mul_zero]
  · intro ha
    exact absurd (Finset.mem_Icc.2 ⟨le_rfl, hab⟩) ha

lemma unit_diag_ne_zero (u : (IncidenceAlgebra K X)ˣ) (a : X) : (u : IncidenceAlgebra K X) a a ≠ 0 := by
  intro h
  have := congrArg (fun f : IncidenceAlgebra K X => f a a) u.mul_inv
  simp only [mul_apply, Finset.Icc_self, Finset.sum_singleton, one_apply] at this
  rw [h, zero_mul] at this
  exact zero_ne_one this

/-- The key identity: if `ρ f * u = u * f` for the entries scaled by `r`, then
`r a b * u b b = u a a` for `a ≤ b`. -/
lemma key (σ : X → X → K) (h0 : ∀ a b, σ a b ≠ 0) (h1 : ∀ a, σ a a = 1)
    (hm : ∀ a t b, a ≤ t → t ≤ b → σ a b = σ a t * σ t b) (u : IncidenceAlgebra K X)
    (h : ∀ f, scaleEquiv σ h0 h1 hm f * u = u * f) (a b : X) (hab : a ≤ b) :
    σ a b * u b b = u a a := by
  have e := congrArg (fun f : IncidenceAlgebra K X => f a b) (h (single a b hab))
  rw [mul_right_single _ _ a b hab, mul_left_single _ _ a b hab] at e
  · change σ a b * (single a b hab : IncidenceAlgebra K X) a b * u b b =
      u a a * (single a b hab : IncidenceAlgebra K X) a b at e
    simpa [single] using e
  · intro t ht
    change (if t = a ∧ b = b then (1 : K) else 0) = 0
    rw [if_neg (fun hh => ht hh.1)]
  · intro t ht
    change σ a t * (if a = a ∧ t = b then (1 : K) else 0) = 0
    rw [if_neg (fun hh => ht hh.2), mul_zero]

end General

/-- The weight equal to `c` on the pair `(x, z)` and to `1` elsewhere. -/
def sig (c : ℚ) (a b : Bf) : ℚ := if a = Bf.x ∧ b = Bf.z then c else 1

lemma sig_ne_zero (c : ℚ) (hc : c ≠ 0) (a b : Bf) : sig c a b ≠ 0 := by
  unfold sig; split_ifs <;> simp [hc]

lemma sig_one (c : ℚ) (a : Bf) : sig c a a = 1 := by
  cases a <;> simp [sig]

lemma sig_mul (c : ℚ) (a t b : Bf) (hat : a ≤ t) (htb : t ≤ b) :
    sig c a b = sig c a t * sig c t b := by
  revert hat htb
  cases a <;> cases t <;> cases b <;> intro hat htb <;>
    first | exact absurd hat (by decide) | exact absurd htb (by decide) | simp [sig]

/-- The automorphism scaling the entry at `(x, z)` by `n + 1`. -/
def phi (n : ℕ) : IncidenceAlgebra ℚ Bf ≃ₐ[ℚ] IncidenceAlgebra ℚ Bf :=
  scaleEquiv (sig ((n : ℚ) + 1)) (sig_ne_zero _ (by positivity)) (sig_one _) (sig_mul _)

/-- The weight of the composite `phi n ⁻¹ * phi m`. -/
def sig2 (n m : ℕ) (a b : Bf) : ℚ := (sig ((n : ℚ) + 1) a b)⁻¹ * sig ((m : ℚ) + 1) a b

lemma sig2_ne_zero (n m : ℕ) (a b : Bf) : sig2 n m a b ≠ 0 :=
  mul_ne_zero (inv_ne_zero (sig_ne_zero _ (by positivity) a b)) (sig_ne_zero _ (by positivity) a b)

lemma sig2_one (n m : ℕ) (a : Bf) : sig2 n m a a = 1 := by
  simp [sig2, sig_one]

lemma sig2_mul (n m : ℕ) (a t b : Bf) (hat : a ≤ t) (htb : t ≤ b) :
    sig2 n m a b = sig2 n m a t * sig2 n m t b := by
  unfold sig2
  rw [sig_mul _ a t b hat htb, sig_mul ((m : ℚ) + 1) a t b hat htb, mul_inv]
  ring

lemma comp_eq (n m : ℕ) (f : IncidenceAlgebra ℚ Bf) :
    ((phi n)⁻¹ * phi m) f = scaleEquiv (sig2 n m) (sig2_ne_zero n m) (sig2_one n m)
      (sig2_mul n m) f := by
  ext a b _
  rw [AlgEquiv.mul_apply]
  change (sig ((n : ℚ) + 1) a b)⁻¹ * (sig ((m : ℚ) + 1) a b * f a b) = sig2 n m a b * f a b
  unfold sig2
  ring

lemma sig2_xz (n m : ℕ) : sig2 n m Bf.x Bf.z = ((n : ℚ) + 1)⁻¹ * ((m : ℚ) + 1) := by
  simp [sig2, sig]

lemma sig2_other (n m : ℕ) (a b : Bf) (h : ¬ (a = Bf.x ∧ b = Bf.z)) : sig2 n m a b = 1 := by
  simp only [sig2, sig, if_neg h, inv_one, one_mul]

lemma inj (n m : ℕ)
    (h : (QuotientGroup.mk (phi n) : OMA.S_mo_375597.OuterAut ℚ Bf) = QuotientGroup.mk (phi m)) :
    n = m := by
  rw [QuotientGroup.eq] at h
  obtain ⟨g, hg⟩ := h
  set u : (IncidenceAlgebra ℚ Bf)ˣ := ConjAct.ofConjAct g with hu
  have hgu : g = ConjAct.toConjAct u := by simp [hu]
  have hf : ∀ f, scaleEquiv (sig2 n m) (sig2_ne_zero n m) (sig2_one n m) (sig2_mul n m) f *
      (u : IncidenceAlgebra ℚ Bf) = u * f := by
    intro f
    rw [← comp_eq, ← hg, hgu]
    simp [ConjAct.units_smul_def, mul_assoc]
  have k1 := key _ _ _ _ _ hf Bf.x Bf.z (by decide)
  have k2 := key _ _ _ _ _ hf Bf.x Bf.w (by decide)
  have k3 := key _ _ _ _ _ hf Bf.y Bf.z (by decide)
  have k4 := key _ _ _ _ _ hf Bf.y Bf.w (by decide)
  have hz := unit_diag_ne_zero u Bf.z
  rw [sig2_xz] at k1
  rw [sig2_other n m _ _ (by decide), one_mul] at k2 k3 k4
  have e : ((n : ℚ) + 1)⁻¹ * ((m : ℚ) + 1) = 1 := by
    have : ((n : ℚ) + 1)⁻¹ * ((m : ℚ) + 1) * (u : IncidenceAlgebra ℚ Bf) Bf.z Bf.z =
        (u : IncidenceAlgebra ℚ Bf) Bf.z Bf.z := by
      rw [k1, ← k2, k4, k3]
    exact (mul_eq_right₀ hz).1 this
  have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
  field_simp at e
  have e2 : n + 1 = m + 1 := by exact_mod_cast e.symm
  omega

end OMA.P375597

theorem OMA.solution : type_of% @OMA.S_mo_375597.main := by
  refine ⟨OMA.P375597.Bf, inferInstance, inferInstance, inferInstance, inferInstance,
    OMA.P375597.conn, ℚ, inferInstance, ?_⟩
  exact Infinite.of_injective
    (fun n : ℕ => (QuotientGroup.mk (OMA.P375597.phi n) : OMA.S_mo_375597.OuterAut ℚ _))
    (fun n m h => OMA.P375597.inj n m h)
