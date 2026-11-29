import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Dense and low-mean cases for a scored positive-rank interval patch. The prime-block argument and underlying progression mathematics are due to OpenAI. Thomas Fredrickson with Codex supplied the port and registry specialization. -/
open Real MvPolynomial Set
open scoped NNReal BigOperators
namespace R1DomainWeighted
open MvPolynomial
open scoped Pointwise BigOperators
variable {σ R : Type*} [CommRing R]
noncomputable def weightedSupportLE (w : σ → ℕ) (d : ℕ) : Submodule R (MvPolynomial σ R) :=
  MvPolynomial.restrictSupport R {α | Finsupp.weight w α ≤ d}

theorem weightedSupportLE_monomial (w : σ → ℕ) (α : σ →₀ ℕ) (r : R) :
    monomial α r ∈ weightedSupportLE w (Finsupp.weight w α) := by
  apply (monomial_mem_restrictSupport R).mpr
  left
  change Finsupp.weight w α ≤ Finsupp.weight w α
  exact le_rfl

theorem weightedSupportLE_mul {w : σ → ℕ} {d e : ℕ} {p q : MvPolynomial σ R}
    (hp : p ∈ weightedSupportLE w d) (hq : q ∈ weightedSupportLE w e) :
    p * q ∈ weightedSupportLE w (d + e) := by
  classical
  intro α hα
  obtain ⟨β, hβ, γ, hγ, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hα)
  exact (map_add (Finsupp.weight w) β γ).trans_le (Nat.add_le_add (hp hβ) (hq hγ))

end R1DomainWeighted

namespace R1DomainWeighted

open MvPolynomial
open scoped BigOperators

variable {σ τ R : Type*} [CommRing R]

theorem weightedSupportLE_mono {w : σ → ℕ} {d e : ℕ} {p : MvPolynomial σ R}
    (hde : d ≤ e) (hp : p ∈ weightedSupportLE w d) : p ∈ weightedSupportLE w e :=
  fun _ h => (hp h).trans hde

theorem weightedSupportLE_C (w : σ → ℕ) (d : ℕ) (r : R) :
    C r ∈ weightedSupportLE w d := by
  exact (monomial_mem_restrictSupport R).mpr (Or.inl (by simp))

theorem weightedSupportLE_X (w : σ → ℕ) (i : σ) :
    (X i : MvPolynomial σ R) ∈ weightedSupportLE w (w i) := by
  simpa only [X, Finsupp.weight_single, one_smul] using
    weightedSupportLE_monomial w (Finsupp.single i 1) (1 : R)

theorem weightedSupportLE_pow {w : σ → ℕ} {d : ℕ} {p : MvPolynomial σ R}
    (hp : p ∈ weightedSupportLE w d) (n : ℕ) :
    p ^ n ∈ weightedSupportLE w (n * d) := by
  induction n with
  | zero => simpa using weightedSupportLE_C w 0 (1 : R)
  | succ n ih =>
    simpa only [pow_succ, Nat.succ_mul] using weightedSupportLE_mul ih hp

theorem weightedSupportLE_prod {ι : Type*} (s : Finset ι) (w : σ → ℕ)
    (f : ι → MvPolynomial σ R) (d : ι → ℕ)
    (hf : ∀ i ∈ s, f i ∈ weightedSupportLE w (d i)) :
    (∏ i ∈ s, f i) ∈ weightedSupportLE w (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weightedSupportLE_C w 0 (1 : R)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact weightedSupportLE_mul (hf i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem weightedSupportLE_aeval_monomial (w : σ → ℕ) (v : τ → ℕ)
    (f : σ → MvPolynomial τ R) (hf : ∀ i, f i ∈ weightedSupportLE v (w i))
    (α : σ →₀ ℕ) (r : R) :
    aeval (R := R) f (monomial α r) ∈ weightedSupportLE v (Finsupp.weight w α) := by
  classical
  rw [aeval_monomial]
  have hprod := weightedSupportLE_prod α.support v (fun i => f i ^ α i)
    (fun i => α i * w i) (fun i _ => weightedSupportLE_pow (hf i) (α i))
  have hweight : (∑ i ∈ α.support, α i * w i) = Finsupp.weight w α := by
    simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Nat.cast_id]
  rw [hweight] at hprod
  simpa only [zero_add, MvPolynomial.algebraMap_eq, Finsupp.prod] using
    weightedSupportLE_mul (weightedSupportLE_C v 0 r) hprod

theorem weightedSupportLE_aeval (w : σ → ℕ) (v : τ → ℕ)
    (f : σ → MvPolynomial τ R) (hf : ∀ i, f i ∈ weightedSupportLE v (w i))
    {p : MvPolynomial σ R} {d : ℕ} (hp : p ∈ weightedSupportLE w d) :
    aeval (R := R) f p ∈ weightedSupportLE v d := by
  classical
  rw [← p.support_sum_monomial_coeff, map_sum]
  apply (weightedSupportLE v d).sum_mem
  intro α hα
  exact weightedSupportLE_mono (hp hα) (weightedSupportLE_aeval_monomial w v f hf α _)
end R1DomainWeighted

open R1DomainWeighted
namespace R1Translate

def Patch (k d : ℕ) (U : ℝ) (g : ℕ → ℝ) : Prop :=
∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
      (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ k-2) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
        (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) ∧
      LipschitzWith L φ ∧ (L : ℝ)+1 ≤ exp U ∧ ∀ t, g t = ∑' z : Fin d → ℤ,
        φ (fun i => (z i : ℝ) - aeval
          (Sum.elim (fun _ => (t : ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (P i))

theorem offset {k d : ℕ} {U : ℝ} {g : ℕ → ℝ} (h : Patch k d U g) (b : ℕ) :
    Patch k d U (fun i => g (b+i)) := by
  classical
  obtain ⟨w,P,φ,L,hm,hw,hP,hφ,hz,hL,hU,hg⟩ := h
  let W (i : Fin d) := Sum.elim (fun _ : Unit => 1) (fun t : Fin i.val => w (t.castLE i.isLt.le))
  let S (i : Fin d) : Unit ⊕ Fin i.val → MvPolynomial (Unit ⊕ Fin i.val) ℝ :=
    Sum.elim (fun j => C (b:ℝ) + X (Sum.inl j)) (fun t => X (Sum.inr t))
  let Q (i : Fin d) := aeval (S i) (P i)
  have hS (i : Fin d) (u : Unit ⊕ Fin i.val) :
      S i u ∈ weightedSupportLE (W i) (W i u) := by
    cases u with
    | inl j => exact (weightedSupportLE _ _).add_mem (weightedSupportLE_C _ _ _) (weightedSupportLE_X _ _)
    | inr j => exact weightedSupportLE_X _ _
  refine ⟨w,Q,φ,L,hm,hw,(fun i => weightedSupportLE_aeval (W i) (W i) (S i) (hS i) (hP i)),hφ,hz,hL,hU,?_⟩
  intro t
  change g (b+t) = _
  rw [hg]
  congr 1
  funext z
  congr 1
  funext i
  congr 1
  dsimp only [Q]
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun h => aeval h (P i))
  funext u
  cases u <;> simp [S,Nat.cast_add]

theorem cost_mono {k d : ℕ} {U V : ℝ} {g : ℕ → ℝ} (h : Patch k d U g) (hUV : U ≤ V) : Patch k d V g := by
  obtain ⟨w,P,φ,L,hm,hw,hP,hφ,hz,hL,hU,hg⟩ := h
  exact ⟨w,P,φ,L,hm,hw,hP,hφ,hz,hL,hU.trans (exp_le_exp.mpr hUV),hg⟩

end R1Translate

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k hk patch r U V g hUV hg m
  exact R1Translate.cost_mono (R1Translate.offset (k:=k) hg m) hUV
