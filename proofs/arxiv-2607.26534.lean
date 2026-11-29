import OMAStatements.S_arxiv_2607_26534
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.FieldTheory.Minpoly.Basic

namespace OMAProof_arxiv_2607_26534

open scoped BigOperators
open OMA.S_arxiv_2607_26534

/-! ### Section 1: Characters on `ZMod N` and Orthogonality -/

noncomputable def zeta (N : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))

noncomputable def chi (N : ℕ) (x : ZMod N) : ℂ :=
  zeta N ^ x.val

lemma isPrimitiveRoot_zeta {N : ℕ} (hN : N ≠ 0) : IsPrimitiveRoot (zeta N) N :=
  Complex.isPrimitiveRoot_exp N hN

lemma zeta_pow_eq_mod {N : ℕ} (hN : N ≠ 0) (m : ℕ) :
    zeta N ^ m = zeta N ^ (m % N) := by
  have h1 : zeta N ^ N = 1 := (isPrimitiveRoot_zeta hN).pow_eq_one
  conv_lhs => rw [← Nat.div_add_mod m N]
  rw [pow_add, pow_mul, h1, one_pow, one_mul]

lemma chi_natCast {N : ℕ} [NeZero N] (m : ℕ) :
    chi N (m : ZMod N) = zeta N ^ m := by
  simp only [chi, ZMod.val_natCast]
  exact (zeta_pow_eq_mod (NeZero.ne N) m).symm

lemma chi_zero (N : ℕ) : chi N 0 = 1 := by
  simp [chi]

lemma chi_add {N : ℕ} [NeZero N] (x y : ZMod N) :
    chi N (x + y) = chi N x * chi N y := by
  simp only [chi, ZMod.val_add]
  rw [← zeta_pow_eq_mod (NeZero.ne N) (x.val + y.val), pow_add]

lemma chi_nsmul {N : ℕ} [NeZero N] (k : ℕ) (x : ZMod N) :
    chi N (k • x) = chi N x ^ k := by
  induction k with
  | zero => simp [chi_zero]
  | succ k ih =>
    rw [succ_nsmul, chi_add, ih, pow_succ]

lemma chi_natCast_mul {N : ℕ} [NeZero N] (k : ℕ) (x : ZMod N) :
    chi N ((k : ZMod N) * x) = chi N x ^ k := by
  rw [← nsmul_eq_mul, chi_nsmul]

lemma chi_sub {N : ℕ} [NeZero N] (x y : ZMod N) :
    chi N (x - y) = chi N x * chi N (-y) := by
  rw [sub_eq_add_neg, chi_add]

lemma chi_eq_one_iff {N : ℕ} [NeZero N] (x : ZMod N) :
    chi N x = 1 ↔ x = 0 := by
  constructor
  · intro hx
    have hdvd : N ∣ x.val := (isPrimitiveRoot_zeta (NeZero.ne N)).dvd_of_pow_eq_one x.val hx
    have hz : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt x)
    exact (ZMod.val_eq_zero x).mp hz
  · rintro rfl
    exact chi_zero N

lemma sum_chi_mul {N : ℕ} [NeZero N] (y : ZMod N) :
    ∑ u : ZMod N, chi N (u * y) = if y = 0 then (N : ℂ) else 0 := by
  by_cases hy : y = 0
  · subst hy
    simp [chi_zero]
  · simp only [hy, ↓reduceIte]
    have hne : chi N y ≠ 1 := fun h1 => hy ((chi_eq_one_iff y).mp h1)
    have hpow : chi N y ^ N = 1 := by
      rw [← chi_natCast_mul, ZMod.natCast_self, zero_mul, chi_zero]
    have hsum : ∑ u : ZMod N, chi N (u * y) = ∑ k ∈ Finset.range N, chi N y ^ k := by
      refine Finset.sum_bij (fun u _ => u.val) ?_ ?_ ?_ ?_
      · intro u _
        exact Finset.mem_range.mpr (ZMod.val_lt u)
      · intro u₁ _ u₂ _ h
        exact ZMod.val_injective N h
      · intro k hk
        refine ⟨(k : ZMod N), Finset.mem_univ _, ?_⟩
        exact ZMod.val_cast_of_lt (Finset.mem_range.mp hk)
      · intro u _
        conv_lhs => rw [← ZMod.natCast_zmod_val u]
        exact chi_natCast_mul u.val y
    rw [hsum, geom_sum_eq hne, hpow, sub_self, zero_div]

lemma fourier_inversion_const {N : ℕ} [NeZero N] (f : ZMod N → ℂ)
    (hf : ∀ v : ZMod N, v ≠ 0 → ∑ j : ZMod N, f j * chi N (v * j) = 0) :
    ∀ j₁ j₂ : ZMod N, f j₁ = f j₂ := by
  have hval : ∀ k : ZMod N, (N : ℂ) * f k = ∑ j : ZMod N, f j := by
    intro k
    have h1 : ∑ v : ZMod N, chi N (-(v * k)) * (∑ j : ZMod N, f j * chi N (v * j)) =
        ∑ j : ZMod N, f j := by
      rw [Finset.sum_eq_single (0 : ZMod N)]
      · simp [chi_zero]
      · intro v _ hv
        rw [hf v hv, mul_zero]
      · intro h0
        exact absurd (Finset.mem_univ _) h0
    have h2 : ∑ v : ZMod N, chi N (-(v * k)) * (∑ j : ZMod N, f j * chi N (v * j)) =
        (N : ℂ) * f k := by
      calc ∑ v : ZMod N, chi N (-(v * k)) * (∑ j : ZMod N, f j * chi N (v * j))
          = ∑ v : ZMod N, ∑ j : ZMod N, f j * (chi N (v * j) * chi N (-(v * k))) := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
        _ = ∑ j : ZMod N, f j * (∑ v : ZMod N, chi N (v * (j - k))) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ => ?_
              congr 1
              rw [← chi_sub, mul_sub]
        _ = ∑ j : ZMod N, f j * (if j - k = 0 then (N : ℂ) else 0) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [sum_chi_mul]
        _ = (N : ℂ) * f k := by
              rw [Finset.sum_eq_single k]
              · simp [mul_comm]
              · intro j _ hjk
                have : j - k ≠ 0 := sub_ne_zero.mpr hjk
                simp [this]
              · intro hk
                exact absurd (Finset.mem_univ _) hk
    exact h2.symm.trans h1
  intro j₁ j₂
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  exact mul_left_cancel₀ hN' ((hval j₁).trans (hval j₂).symm)

/-! ### Section 2: Spectral Pairs and Symmetry -/

def SpectralPair {N : ℕ} (A S : Finset (ZMod N)) : Prop :=
  A.Nonempty ∧ S.card = A.card ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∑ a ∈ A, chi N ((x - y) * a) = 0

lemma spectral_iff_exists_pair {N : ℕ} (A : Finset (ZMod N)) :
    Spectral A ↔ ∃ S : Finset (ZMod N), SpectralPair A S := by
  simp only [Spectral, SpectralPair, chi, zeta]
  constructor
  · rintro ⟨hA, S, hcard, horth⟩
    exact ⟨S, hA, hcard, horth⟩
  · rintro ⟨S, hA, hcard, horth⟩
    exact ⟨hA, S, hcard, horth⟩

lemma spectralPair_symm {N : ℕ} [NeZero N] {A S : Finset (ZMod N)}
    (h : SpectralPair A S) : SpectralPair S A := by
  rcases h with ⟨hA, hcard, horth⟩
  have hS : S.Nonempty := by
    rw [← Finset.card_pos, hcard]
    exact Finset.card_pos.mpr hA
  refine ⟨hS, hcard.symm, ?_⟩
  have hAcard_ne : (A.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hA).ne'
  let e : ↥A ≃ ↥S := Fintype.equivOfCardEq (by simp [hcard])
  let M : Matrix (↥A) (↥S) ℂ := Matrix.of fun a s => chi N (s.1 * a.1)
  let M' : Matrix (↥S) (↥A) ℂ := Matrix.of fun s a => (A.card : ℂ)⁻¹ * chi N (-(s.1 * a.1))
  have hM'M : M' * M = 1 := by
    ext s₁ s₂
    simp only [Matrix.mul_apply, M', M, Matrix.of_apply, Matrix.one_apply]
    have hfactor :
        ∑ a : ↥A, (A.card : ℂ)⁻¹ * chi N (-(s₁.1 * a.1)) * chi N (s₂.1 * a.1) =
          (A.card : ℂ)⁻¹ * ∑ a ∈ A, chi N ((s₂.1 - s₁.1) * a) := by
      rw [← Finset.sum_coe_sort A, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_assoc, ← chi_add]
      congr 2
      ring
    rw [hfactor]
    by_cases hs : s₁ = s₂
    · subst hs
      simp [chi_zero, hAcard_ne]
    · have hs' : s₂.1 ≠ s₁.1 := fun heq => hs (Subtype.ext heq.symm)
      rw [horth s₂.1 s₂.2 s₁.1 s₁.2 hs', mul_zero, if_neg hs]
  have hMM' : M * M' = 1 := (Matrix.mul_eq_one_comm_of_equiv e.symm).mp hM'M
  intro a₁ ha₁ a₂ ha₂ hne
  have hent := congr_fun (congr_fun hMM' ⟨a₁, ha₁⟩) ⟨a₂, ha₂⟩
  have hne' : (⟨a₁, ha₁⟩ : ↥A) ≠ ⟨a₂, ha₂⟩ := fun heq => hne (congr_arg Subtype.val heq)
  simp only [Matrix.mul_apply, M, M', Matrix.of_apply, Matrix.one_apply, if_neg hne'] at hent
  have hfactor :
      ∑ s : ↥S, chi N (s.1 * a₁) * ((A.card : ℂ)⁻¹ * chi N (-(s.1 * a₂))) =
        (A.card : ℂ)⁻¹ * ∑ s ∈ S, chi N ((a₁ - a₂) * s) := by
    rw [← Finset.sum_coe_sort S, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_left_comm, ← chi_add]
    congr 2
    ring
  rw [hfactor] at hent
  exact (mul_eq_zero.mp hent).resolve_left (inv_ne_zero hAcard_ne)

/-! ### Section 3: Square-Free Tiling, Tijdeman-Sands Prime Dilation, and T → S -/

def TilesWith {N : ℕ} (A B : Finset (ZMod N)) : Prop :=
  ∀ x : ZMod N, ∃! ab : ↥A × ↥B, (ab.1 : ZMod N) + (ab.2 : ZMod N) = x

def sumCount {N : ℕ} (A B : Finset (ZMod N)) (f : ZMod N → ZMod N) (x : ZMod N) : ℕ :=
  ((A ×ˢ B).filter fun ab => ab.1 + f ab.2 = x).card

lemma sum_sumCount {N : ℕ} [NeZero N] (A B : Finset (ZMod N)) (f : ZMod N → ZMod N) :
    ∑ x : ZMod N, sumCount A B f x = A.card * B.card := by
  simp only [sumCount]
  rw [← Finset.card_biUnion]
  · have huniv : (Finset.univ : Finset (ZMod N)).biUnion
        (fun x => (A ×ˢ B).filter fun ab => ab.1 + f ab.2 = x) = A ×ˢ B := by
      ext ab
      simp
    rw [huniv, Finset.card_product]
  · intro x _ y _ hxy
    refine Finset.disjoint_left.mpr fun ab h1 h2 => hxy ?_
    rw [Finset.mem_filter] at h1 h2
    exact h1.2.symm.trans h2.2

lemma tilesWith_iff_sumCount {N : ℕ} (A B : Finset (ZMod N)) :
    TilesWith A B ↔ ∀ x : ZMod N, sumCount A B id x = 1 := by
  constructor
  · intro h x
    rcases h x with ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hsum, huniq⟩
    rw [sumCount, Finset.card_eq_one]
    refine ⟨(a, b), ?_⟩
    ext ⟨a', b'⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Prod.mk.injEq, id_eq]
    constructor
    · rintro ⟨⟨ha', hb'⟩, heq⟩
      have := huniq (⟨a', ha'⟩, ⟨b', hb'⟩) heq
      simpa using this
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨ha, hb⟩, hsum⟩
  · intro h x
    obtain ⟨⟨a, b⟩, hmem⟩ := Finset.card_eq_one.mp (h x)
    have hab : (a, b) ∈ (A ×ˢ B).filter (fun ab => ab.1 + id ab.2 = x) := by
      rw [hmem]
      exact Finset.mem_singleton_self _
    rw [Finset.mem_filter, Finset.mem_product] at hab
    refine ⟨(⟨a, hab.1.1⟩, ⟨b, hab.1.2⟩), hab.2, ?_⟩
    rintro ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ heq
    have hmem' : (a', b') ∈ (A ×ˢ B).filter (fun ab => ab.1 + id ab.2 = x) := by
      simp only [Finset.mem_filter, Finset.mem_product, id_eq]
      exact ⟨⟨ha', hb'⟩, heq⟩
    rw [hmem, Finset.mem_singleton] at hmem'
    rcases Prod.mk.inj hmem' with ⟨rfl, rfl⟩
    rfl

lemma tilesWith_card {N : ℕ} [NeZero N] {A B : Finset (ZMod N)} (h : TilesWith A B) :
    A.card * B.card = N := by
  have h1 := sum_sumCount A B id
  rw [← h1]
  have h2 : ∑ x : ZMod N, sumCount A B id x = ∑ _x : ZMod N, (1 : ℕ) :=
    Finset.sum_congr rfl fun x _ => (tilesWith_iff_sumCount A B).mp h x
  rw [h2, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_one]

lemma tilesWith_nonempty {N : ℕ} [NeZero N] {A B : Finset (ZMod N)} (h : TilesWith A B) :
    A.Nonempty ∧ B.Nonempty := by
  have hmul := tilesWith_card h
  have hpos : 0 < A.card * B.card := by
    rw [hmul]
    exact Nat.pos_of_ne_zero (NeZero.ne N)
  exact ⟨Finset.card_pos.mp (Nat.pos_of_mul_pos_right hpos),
         Finset.card_pos.mp (Nat.pos_of_mul_pos_left hpos)⟩

lemma addMonoidAlgebra_natCast_eq (N p : ℕ) [NeZero N] [Fact p.Prime] (n : ℕ) :
    (n : AddMonoidAlgebra (ZMod p) (ZMod N)) = AddMonoidAlgebra.single (0 : ZMod N) (n : ZMod p) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, Nat.cast_succ, ih, AddMonoidAlgebra.one_def, AddMonoidAlgebra.single_add]

lemma addMonoidAlgebra_charP (N p : ℕ) [NeZero N] [Fact p.Prime] :
    CharP (AddMonoidAlgebra (ZMod p) (ZMod N)) p := by
  refine ⟨fun n => ?_⟩
  constructor
  · intro hn
    have h0 : ((n : AddMonoidAlgebra (ZMod p) (ZMod N)).coeff 0) = 0 := by rw [hn]; simp
    rw [addMonoidAlgebra_natCast_eq N p n] at h0
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h0
    exact (ZMod.natCast_eq_zero_iff n p).mp h0
  · intro hdvd
    rw [addMonoidAlgebra_natCast_eq N p n, (ZMod.natCast_eq_zero_iff n p).mpr hdvd,
      AddMonoidAlgebra.single_zero]

lemma addMonoidAlgebra_sum_mul_coeff {N p : ℕ} [NeZero N] [Fact p.Prime]
    (A B : Finset (ZMod N)) (f : ZMod N → ZMod N) (x : ZMod N) :
    ((∑ a ∈ A, AddMonoidAlgebra.single a (1 : ZMod p)) *
      (∑ b ∈ B, AddMonoidAlgebra.single (f b) (1 : ZMod p))).coeff x =
      (sumCount A B f x : ZMod p) := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, AddMonoidAlgebra.single_mul_single, one_mul]
  rw [← Finset.sum_product']
  rw [AddMonoidAlgebra.coeff_sum]
  simp_rw [AddMonoidAlgebra.coeff_single]
  rw [Finsupp.finsetSum_apply]
  simp_rw [Finsupp.single_apply]
  rw [Finset.sum_boole, sumCount]

lemma tilesWith_prime_mul {N p : ℕ} [NeZero N] (hp : p.Prime)
    {A B : Finset (ZMod N)} (ht : TilesWith A B) (hndvd : ¬ p ∣ B.card) :
    Set.InjOn (fun b : ZMod N => (p : ZMod N) * b) B ∧
      TilesWith A (B.image fun b => (p : ZMod N) * b) := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (AddMonoidAlgebra (ZMod p) (ZMod N)) p := addMonoidAlgebra_charP N p
  have : ExpChar (AddMonoidAlgebra (ZMod p) (ZMod N)) p := ExpChar.prime hp
  let fA : AddMonoidAlgebra (ZMod p) (ZMod N) := ∑ a ∈ A, AddMonoidAlgebra.single a 1
  let fB : AddMonoidAlgebra (ZMod p) (ZMod N) := ∑ b ∈ B, AddMonoidAlgebra.single b 1
  let J : AddMonoidAlgebra (ZMod p) (ZMod N) := ∑ g : ZMod N, AddMonoidAlgebra.single g 1
  have hJ_coeff : ∀ x : ZMod N, J.coeff x = 1 := by
    intro x
    simp only [J, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
      Finsupp.finsetSum_apply, Finsupp.single_apply]
    simp
  have hfAB : fA * fB = J := by
    apply AddMonoidAlgebra.ext
    ext x
    rw [hJ_coeff]
    dsimp only [fA, fB]
    have hcoeff := addMonoidAlgebra_sum_mul_coeff (p := p) A B id x
    simp only [id_eq] at hcoeff
    rw [hcoeff]
    have h1 := (tilesWith_iff_sumCount A B).mp ht x
    simp [h1]
  have hsingle_J : ∀ b : ZMod N, AddMonoidAlgebra.single b (1 : ZMod p) * J = J := by
    intro b
    apply AddMonoidAlgebra.ext
    ext x
    rw [hJ_coeff]
    simp only [J, Finset.mul_sum, AddMonoidAlgebra.single_mul_single, one_mul,
      AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
      Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_eq_single (x - b)]
    · simp
    · intro g _ hg
      have : b + g ≠ x := fun h => hg (eq_sub_of_add_eq' h)
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hfB_J : fB * J = (B.card : ZMod p) • J := by
    simp only [fB, Finset.sum_mul, hsingle_J, Finset.sum_const, Nat.cast_smul_eq_nsmul]
  have hfB_pow_J : ∀ k : ℕ, fB ^ k * J = ((B.card : ZMod p) ^ k) • J := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, ih, Algebra.mul_smul_comm, hfB_J, smul_smul, pow_succ]
  have hBp_ne : (B.card : ZMod p) ≠ 0 := by
    intro h0
    exact hndvd ((ZMod.natCast_eq_zero_iff B.card p).mp h0)
  have hfermat : (B.card : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hBp_ne
  have hfABp : fA * fB ^ p = J := by
    have hp1 : 1 ≤ p := hp.one_le
    calc fA * fB ^ p = fA * (fB * fB ^ (p - 1)) := by
          congr 1
          rw [← pow_succ', Nat.sub_add_cancel hp1]
      _ = (fA * fB) * fB ^ (p - 1) := by rw [mul_assoc]
      _ = fB ^ (p - 1) * J := by rw [hfAB, mul_comm]
      _ = ((B.card : ZMod p) ^ (p - 1)) • J := hfB_pow_J (p - 1)
      _ = J := by rw [hfermat, one_smul]
  have hfBp : fB ^ p = ∑ b ∈ B, AddMonoidAlgebra.single ((p : ZMod N) * b) (1 : ZMod p) := by
    have hfrob : fB ^ p = frobenius (AddMonoidAlgebra (ZMod p) (ZMod N)) p fB :=
      (frobenius_def (R := AddMonoidAlgebra (ZMod p) (ZMod N)) (p := p) fB).symm
    rw [hfrob]
    simp only [fB, map_sum, frobenius_def, AddMonoidAlgebra.single_pow, one_pow, nsmul_eq_mul]
  have hcount_mod : ∀ x : ZMod N,
      (sumCount A B (fun b => (p : ZMod N) * b) x : ZMod p) = 1 := by
    intro x
    have h := congr_arg (fun F : AddMonoidAlgebra (ZMod p) (ZMod N) => F.coeff x) hfABp
    rw [hfBp, addMonoidAlgebra_sum_mul_coeff, hJ_coeff] at h
    exact h
  have hcount_ge : ∀ x : ZMod N, 1 ≤ sumCount A B (fun b => (p : ZMod N) * b) x := by
    intro x
    by_contra h0
    have hze : sumCount A B (fun b => (p : ZMod N) * b) x = 0 := by omega
    have hm := hcount_mod x
    rw [hze, Nat.cast_zero] at hm
    exact zero_ne_one hm
  have hsum_eq : ∑ x : ZMod N, sumCount A B (fun b => (p : ZMod N) * b) x =
      ∑ _x : ZMod N, (1 : ℕ) := by
    rw [sum_sumCount, tilesWith_card ht, Finset.sum_const, Finset.card_univ, ZMod.card,
      smul_eq_mul, mul_one]
  have hcount_eq : ∀ x : ZMod N, sumCount A B (fun b => (p : ZMod N) * b) x = 1 := by
    have hle : ∀ x ∈ (Finset.univ : Finset (ZMod N)),
        1 ≤ sumCount A B (fun b => (p : ZMod N) * b) x := fun x _ => hcount_ge x
    have hiff := (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq.symm
    exact fun x => (hiff x (Finset.mem_univ x)).symm
  have hinj : Set.InjOn (fun b : ZMod N => (p : ZMod N) * b) B := by
    intro b₁ hb₁ b₂ hb₂ heq
    dsimp only at heq
    obtain ⟨a, ha⟩ := (tilesWith_nonempty ht).1
    have h1 := hcount_eq (a + (p : ZMod N) * b₁)
    obtain ⟨ab₀, hab₀⟩ := Finset.card_eq_one.mp h1
    have hm1 : (a, b₁) ∈ (A ×ˢ B).filter (fun ab => ab.1 + (p : ZMod N) * ab.2 = a + (p : ZMod N) * b₁) := by
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨ha, hb₁⟩, rfl⟩
    have hm2 : (a, b₂) ∈ (A ×ˢ B).filter (fun ab => ab.1 + (p : ZMod N) * ab.2 = a + (p : ZMod N) * b₁) := by
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨ha, hb₂⟩, by dsimp only; rw [heq]⟩
    rw [hab₀, Finset.mem_singleton] at hm1 hm2
    exact congr_arg Prod.snd (hm1.trans hm2.symm)
  refine ⟨hinj, (tilesWith_iff_sumCount A (B.image fun b => (p : ZMod N) * b)).mpr fun x => ?_⟩
  have hcard_eq : sumCount A (B.image fun b => (p : ZMod N) * b) id x =
      sumCount A B (fun b => (p : ZMod N) * b) x := by
    simp only [sumCount, id_eq]
    refine (Finset.card_bij (fun ab _ => (ab.1, (p : ZMod N) * ab.2)) ?_ ?_ ?_).symm
    · intro ab hab
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hab ⊢
      exact ⟨⟨hab.1.1, ⟨ab.2, hab.1.2, rfl⟩⟩, hab.2⟩
    · intro ab₁ hab₁ ab₂ hab₂ heq
      simp only [Finset.mem_filter, Finset.mem_product] at hab₁ hab₂
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      exact Prod.ext h1 (hinj hab₁.1.2 hab₂.1.2 h2)
    · intro ab hab
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hab
      rcases hab.1.2 with ⟨b, hb, hpb⟩
      refine ⟨(ab.1, b), ?_, Prod.ext rfl hpb⟩
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hab.1.1, hb⟩, by rw [hpb]; exact hab.2⟩
  rw [hcard_eq, hcount_eq x]

lemma tilesWith_coprime_mul {N : ℕ} [NeZero N] :
    ∀ t : ℕ, 0 < t → ∀ {A B : Finset (ZMod N)}, TilesWith A B → Nat.Coprime t B.card →
      (B.image fun b => (t : ZMod N) * b).card = B.card ∧
        TilesWith A (B.image fun b => (t : ZMod N) * b) := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht A B htile hcop
    by_cases ht1 : t = 1
    · subst ht1
      have himg : B.image (fun b : ZMod N => ((1 : ℕ) : ZMod N) * b) = B := by
        ext x; simp
      rw [himg]
      exact ⟨rfl, htile⟩
    · let q := t.minFac
      have hq_prime : q.Prime := Nat.minFac_prime ht1
      have hq_dvd : q ∣ t := Nat.minFac_dvd t
      have hq_ndvd : ¬ q ∣ B.card := by
        intro hd
        have := Nat.dvd_gcd hq_dvd hd
        rw [hcop.gcd_eq_one] at this
        exact hq_prime.not_dvd_one this
      obtain ⟨hinj1, htile1⟩ := tilesWith_prime_mul hq_prime htile hq_ndvd
      let B₁ := B.image fun b : ZMod N => (q : ZMod N) * b
      have hB₁_card : B₁.card = B.card := Finset.card_image_of_injOn hinj1
      let t' := t / q
      have ht'_lt : t' < t := Nat.div_lt_self ht hq_prime.one_lt
      have ht'_pos : 0 < t' := Nat.div_pos (Nat.le_of_dvd ht hq_dvd) hq_prime.pos
      have ht_eq : q * t' = t := Nat.mul_div_cancel' hq_dvd
      have hcop' : Nat.Coprime t' B₁.card := by
        rw [hB₁_card]
        exact hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hq_dvd)
      obtain ⟨hcard2, htile2⟩ := ih t' ht'_lt ht'_pos htile1 hcop'
      have himg_eq : B₁.image (fun b : ZMod N => (t' : ZMod N) * b) =
          B.image (fun b : ZMod N => (t : ZMod N) * b) := by
        ext x
        simp only [B₁, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
          refine ⟨b, hb, ?_⟩
          rw [← mul_assoc, ← Nat.cast_mul, mul_comm t' q, ht_eq]
        · rintro ⟨b, hb, rfl⟩
          refine ⟨(q : ZMod N) * b, ⟨b, hb, rfl⟩, ?_⟩
          rw [← mul_assoc, ← Nat.cast_mul, mul_comm t' q, ht_eq]
      rw [himg_eq] at hcard2 htile2
      rw [hB₁_card] at hcard2
      exact ⟨hcard2, htile2⟩

def subgpFinset (N ℓ : ℕ) [NeZero N] : Finset (ZMod N) :=
  Finset.univ.image fun x : ZMod N => (ℓ : ZMod N) * x

lemma card_subgpFinset {N ℓ m : ℕ} [NeZero N] (hm : m ≠ 0) (hprod : ℓ * m = N) :
    (subgpFinset N ℓ).card = m := by
  have : NeZero m := ⟨hm⟩
  have hℓ : ℓ ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hprod; exact NeZero.ne N hprod.symm
  have hcard : (subgpFinset N ℓ).card = (Finset.univ : Finset (ZMod m)).card := by
    refine (Finset.card_bij (fun y _ => (ℓ : ZMod N) * (y.val : ZMod N)) ?_ ?_ ?_).symm
    · intro y _
      exact Finset.mem_image.mpr ⟨(y.val : ZMod N), Finset.mem_univ _, rfl⟩
    · intro y₁ _ y₂ _ heq
      have hval_eq : (ℓ : ℤ) * (y₁.val : ℤ) ≡ (ℓ : ℤ) * (y₂.val : ℤ) [ZMOD (N : ℤ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]
        simpa using heq
      have hdvd : ((ℓ * m : ℕ) : ℤ) ∣ (ℓ : ℤ) * ((y₁.val : ℤ) - (y₂.val : ℤ)) := by
        rw [hprod]
        have := hval_eq.symm.dvd
        simpa [mul_sub] using this
      rw [Nat.cast_mul] at hdvd
      have hdvd' : (m : ℤ) ∣ (y₁.val : ℤ) - (y₂.val : ℤ) :=
        (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hℓ)).mp hdvd
      have hmod : (y₁.val : ZMod m) = (y₂.val : ZMod m) := by
        have := (ZMod.intCast_eq_intCast_iff (y₁.val : ℤ) (y₂.val : ℤ) m).mpr
          (Int.modEq_iff_dvd.mpr (by simpa using hdvd'.neg_right))
        simpa using this
      simpa using hmod
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
      refine ⟨(x.val : ZMod m), Finset.mem_univ _, ?_⟩
      have hmod : x.val ≡ (x.val : ZMod m).val [MOD m] := by
        rw [ZMod.val_natCast]
        exact (Nat.mod_modEq x.val m).symm
      have hmul : ℓ * x.val ≡ ℓ * (x.val : ZMod m).val [MOD (ℓ * m)] := hmod.mul_left' ℓ
      have hmul' : ℓ * x.val ≡ ℓ * (x.val : ZMod m).val [MOD N] := hprod ▸ hmul
      have hcast := (ZMod.natCast_eq_natCast_iff (ℓ * x.val) (ℓ * (x.val : ZMod m).val) N).mpr hmul'
      simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using hcast.symm
  rw [hcard, Finset.card_univ, ZMod.card]

lemma coprime_of_squarefree_mul {a b : ℕ} (h : Squarefree (a * b)) : Nat.Coprime a b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  let q := (Nat.gcd a b).minFac
  have hq : q.Prime := Nat.minFac_prime hne
  have hqd : q ∣ Nat.gcd a b := Nat.minFac_dvd _
  have hqa : q ∣ a := dvd_trans hqd (Nat.gcd_dvd_left a b)
  have hqb : q ∣ b := dvd_trans hqd (Nat.gcd_dvd_right a b)
  have hunit : IsUnit q := h q (mul_dvd_mul hqa hqb)
  exact hq.ne_one (Nat.isUnit_iff.mp hunit)

lemma tilesWith_subgroup_of_squarefree {N : ℕ} [NeZero N] (hsq : Squarefree N)
    {A B : Finset (ZMod N)} (ht : TilesWith A B) :
    TilesWith A (subgpFinset N A.card) := by
  have hmul : A.card * B.card = N := tilesWith_card ht
  have hposA : 0 < A.card := Finset.card_pos.mpr (tilesWith_nonempty ht).1
  have hposB : 0 < B.card := Finset.card_pos.mpr (tilesWith_nonempty ht).2
  have hcop : Nat.Coprime A.card B.card := coprime_of_squarefree_mul (hmul.symm ▸ hsq)
  obtain ⟨hcard', htile'⟩ := tilesWith_coprime_mul A.card hposA ht hcop
  have hsub : B.image (fun b : ZMod N => (A.card : ZMod N) * b) ⊆ subgpFinset N A.card := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨b, _, rfl⟩
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
  have hcard_sub : (subgpFinset N A.card).card = B.card :=
    card_subgpFinset hposB.ne' hmul
  have heq : B.image (fun b : ZMod N => (A.card : ZMod N) * b) = subgpFinset N A.card :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard', hcard_sub])
  rwa [← heq]

lemma tiles_imp_spectral_of_squarefree {N : ℕ} [NeZero N] (hsq : Squarefree N)
    {A : Finset (ZMod N)} (ht : Tiles A) : Spectral A := by
  rcases ht with ⟨B, hAB⟩
  have hsub := tilesWith_subgroup_of_squarefree hsq hAB
  have hmul : A.card * B.card = N := tilesWith_card hAB
  have hA_ne : A.Nonempty := (tilesWith_nonempty hAB).1
  have hB_ne : B.Nonempty := (tilesWith_nonempty hAB).2
  let ℓ := A.card
  let m := B.card
  have hℓ : ℓ ≠ 0 := (Finset.card_pos.mpr hA_ne).ne'
  have hm : m ≠ 0 := (Finset.card_pos.mpr hB_ne).ne'
  have : NeZero ℓ := ⟨hℓ⟩
  have : NeZero m := ⟨hm⟩
  rw [spectral_iff_exists_pair]
  refine ⟨subgpFinset N m, hA_ne, ?_, ?_⟩
  · exact card_subgpFinset hℓ (by rw [mul_comm]; exact hmul)
  · have hbij : Set.InjOn (fun a : ZMod N => (a.val : ZMod ℓ)) A := by
      intro a₁ ha₁ a₂ ha₂ heq
      have hmod : (a₁.val : ℤ) ≡ (a₂.val : ℤ) [ZMOD (ℓ : ℤ)] :=
        (ZMod.intCast_eq_intCast_iff (a₁.val : ℤ) (a₂.val : ℤ) ℓ).mp (by simpa using heq)
      obtain ⟨t, ht_eq⟩ := Int.modEq_iff_dvd.mp hmod.symm
      have hdiff : a₁ - a₂ = (ℓ : ZMod N) * (t : ZMod N) := by
        have h1 : (((a₁.val : ℤ) - (a₂.val : ℤ) : ℤ) : ZMod N) = (((ℓ : ℤ) * t : ℤ) : ZMod N) := by
          rw [ht_eq]
        simpa [ZMod.natCast_zmod_val] using h1
      have hmem_sub : a₁ - a₂ ∈ subgpFinset N ℓ :=
        Finset.mem_image.mpr ⟨(t : ZMod N), Finset.mem_univ _, hdiff.symm⟩
      have h0_sub : (0 : ZMod N) ∈ subgpFinset N ℓ :=
        Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
      rcases hsub a₁ with ⟨_, _, huniq⟩
      have h1 := huniq (⟨a₁, ha₁⟩, ⟨0, h0_sub⟩) (by simp)
      have h2 := huniq (⟨a₂, ha₂⟩, ⟨a₁ - a₂, hmem_sub⟩) (by simp)
      exact congr_arg (fun p : ↥A × ↥(subgpFinset N ℓ) => p.1.1) (h1.trans h2.symm)
    have hsurj : A.image (fun a : ZMod N => (a.val : ZMod ℓ)) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_image_of_injOn hbij, ZMod.card]
    intro x hx y hy hne
    rcases Finset.mem_image.mp hx with ⟨u₁, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨u₂, _, rfl⟩
    let u : ZMod N := u₁ - u₂
    have hxy : (m : ZMod N) * u₁ - (m : ZMod N) * u₂ = (m : ZMod N) * u := by
      simp [u, mul_sub]
    rw [hxy]
    have hu_ne : (u.val : ZMod ℓ) ≠ 0 := by
      intro h0
      have hdvd : ℓ ∣ u.val := (ZMod.natCast_eq_zero_iff u.val ℓ).mp h0
      rcases hdvd with ⟨r, hr⟩
      have hmul0 : (m : ZMod N) * u = 0 := by
        rw [← ZMod.natCast_zmod_val u, hr, Nat.cast_mul, ← mul_assoc, ← Nat.cast_mul,
          mul_comm m ℓ, hmul, ZMod.natCast_self, zero_mul]
      exact hne (sub_eq_zero.mp (hxy.trans hmul0))
    have hterm : ∀ a ∈ A, chi N ((m : ZMod N) * u * a) =
        chi ℓ ((u.val : ZMod ℓ) * (a.val : ZMod ℓ)) := by
      intro a _
      have hz : zeta N ^ m = zeta ℓ := by
        simp only [zeta, ← Complex.exp_nat_mul]
        congr 1
        have hN_eq : (N : ℂ) = (ℓ : ℂ) * (m : ℂ) := by exact_mod_cast hmul.symm
        have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
        have hℓ' : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ
        rw [hN_eq]
        field_simp
      calc chi N ((m : ZMod N) * u * a)
          = chi N (((m * (u.val * a.val) : ℕ) : ZMod N)) := by
              congr 1
              simp [Nat.cast_mul, mul_assoc]
        _ = zeta N ^ (m * (u.val * a.val)) := chi_natCast _
        _ = (zeta N ^ m) ^ (u.val * a.val) := pow_mul _ _ _
        _ = zeta ℓ ^ (u.val * a.val) := by rw [hz]
        _ = chi ℓ (((u.val * a.val : ℕ) : ZMod ℓ)) := (chi_natCast _).symm
        _ = chi ℓ ((u.val : ZMod ℓ) * (a.val : ZMod ℓ)) := by simp [Nat.cast_mul]
    calc ∑ a ∈ A, chi N ((m : ZMod N) * u * a)
        = ∑ a ∈ A, chi ℓ ((u.val : ZMod ℓ) * (a.val : ZMod ℓ)) := Finset.sum_congr rfl hterm
      _ = ∑ r ∈ A.image (fun a : ZMod N => (a.val : ZMod ℓ)), chi ℓ ((u.val : ZMod ℓ) * r) := by
          rw [Finset.sum_image (f := fun r : ZMod ℓ => chi ℓ ((u.val : ZMod ℓ) * r))
            (fun a₁ ha₁ a₂ ha₂ h => hbij ha₁ ha₂ h)]
      _ = ∑ r : ZMod ℓ, chi ℓ (r * (u.val : ZMod ℓ)) := by
          rw [hsurj]
          refine Finset.sum_congr rfl fun r _ => by rw [mul_comm]
      _ = 0 := by
          rw [sum_chi_mul, if_neg hu_ne]

/-! ### Section 4: Cyclotomic Vanishing, Galois Invariance, CRT Splitting, and Cube Rule -/

def VanishesAt (N : ℕ) [NeZero N] (w : ZMod N → ℤ) (d : ℕ) : Prop :=
  ∀ u : ZMod N, addOrderOf u = d → ∑ x : ZMod N, (w x : ℂ) * chi N (u * x) = 0

lemma isPrimitiveRoot_chi {N : ℕ} [NeZero N] (u : ZMod N) :
    IsPrimitiveRoot (chi N u) (addOrderOf u) := by
  have hN : N ≠ 0 := NeZero.ne N
  have hord : addOrderOf u = N / N.gcd u.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val u]
    exact ZMod.addOrderOf_coe u.val hN
  rw [hord]
  let g := N.gcd u.val
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left u.val (Nat.pos_of_ne_zero hN)
  have hg_dvd_N : g ∣ N := Nat.gcd_dvd_left N u.val
  have hg_dvd_u : g ∣ u.val := Nat.gcd_dvd_right N u.val
  have hprim1 : IsPrimitiveRoot (zeta N ^ g) (N / g) :=
    (isPrimitiveRoot_zeta hN).pow_of_dvd hg_pos.ne' hg_dvd_N
  have hcop : (u.val / g).Coprime (N / g) :=
    (Nat.coprime_div_gcd_div_gcd hg_pos).symm
  have hprim2 : IsPrimitiveRoot ((zeta N ^ g) ^ (u.val / g)) (N / g) :=
    hprim1.pow_of_coprime (u.val / g) hcop
  rwa [← pow_mul, Nat.mul_div_cancel' hg_dvd_u] at hprim2

lemma vanishesAt_of_exists {N d : ℕ} [NeZero N] (hd : 0 < d) (w : ZMod N → ℤ)
    (hex : ∃ u : ZMod N, addOrderOf u = d ∧ ∑ x : ZMod N, (w x : ℂ) * chi N (u * x) = 0) :
    VanishesAt N w d := by
  have : NeZero d := ⟨hd.ne'⟩
  rcases hex with ⟨u, hu_ord, hu_sum⟩
  let P : Polynomial ℚ := ∑ x : ZMod N, Polynomial.C (w x : ℚ) * Polynomial.X ^ x.val
  have haeval : ∀ v : ZMod N, Polynomial.aeval (chi N v) P =
      ∑ x : ZMod N, (w x : ℂ) * chi N (v * x) := by
    intro v
    simp only [P, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hcast : (algebraMap ℚ ℂ) (w x : ℚ) = (w x : ℂ) := by simp
    rw [hcast, mul_comm v x, ← chi_natCast_mul x.val v, ZMod.natCast_zmod_val]
  have hPu : Polynomial.aeval (chi N u) P = 0 := by rw [haeval u]; exact hu_sum
  have hprim_u : IsPrimitiveRoot (chi N u) d := hu_ord ▸ isPrimitiveRoot_chi u
  have hirr : Irreducible (Polynomial.cyclotomic d ℚ) := Polynomial.cyclotomic.irreducible_rat hd
  have hmin_u : Polynomial.cyclotomic d ℚ = minpoly ℚ (chi N u) :=
    hprim_u.minpoly_eq_cyclotomic_of_irreducible hirr
  have hdvd : Polynomial.cyclotomic d ℚ ∣ P := by
    rw [hmin_u]
    exact minpoly.dvd ℚ (chi N u) hPu
  intro v hv_ord
  have hprim_v : IsPrimitiveRoot (chi N v) d := hv_ord ▸ isPrimitiveRoot_chi v
  have hmin_v : Polynomial.cyclotomic d ℚ = minpoly ℚ (chi N v) :=
    hprim_v.minpoly_eq_cyclotomic_of_irreducible hirr
  rcases hdvd with ⟨Q, hQ⟩
  rw [← haeval v, hQ, map_mul, hmin_v, minpoly.aeval, zero_mul]

lemma crt_char_split {m n : ℕ} [NeZero m] [NeZero n] (hcop : Nat.Coprime m n) :
    ∃ (a : (ZMod m)ˣ) (b : (ZMod n)ˣ),
      ∀ z : ZMod (m * n),
        chi (m * n) z =
          chi m ((a : ZMod m) * (ZMod.chineseRemainder hcop z).1) *
          chi n ((b : ZMod n) * (ZMod.chineseRemainder hcop z).2) := by
  have hm : m ≠ 0 := NeZero.ne m
  have hn : n ≠ 0 := NeZero.ne n
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  have : NeZero (m * n) := ⟨hmn⟩
  let a := (ZMod.unitOfCoprime n hcop.symm)⁻¹
  let b := (ZMod.unitOfCoprime m hcop)⁻¹
  refine ⟨a, b, fun z => ?_⟩
  have ha : (n : ZMod m) * (a : ZMod m) = 1 := by
    change (ZMod.unitOfCoprime n hcop.symm : ZMod m) * (ZMod.unitOfCoprime n hcop.symm)⁻¹ = 1
    exact Units.mul_inv _
  have hb : (m : ZMod n) * (b : ZMod n) = 1 := by
    change (ZMod.unitOfCoprime m hcop : ZMod n) * (ZMod.unitOfCoprime m hcop)⁻¹ = 1
    exact Units.mul_inv _
  let k : ℕ := n * (a : ZMod m).val + m * (b : ZMod n).val
  have hk_one : (k : ZMod (m * n)) = 1 := by
    apply (ZMod.chineseRemainder hcop).injective
    apply Prod.ext
    · have hfst : (ZMod.chineseRemainder hcop (k : ZMod (m * n))).1 = (k : ZMod m) := by
        rw [map_natCast]; rfl
      rw [hfst, map_one, Prod.fst_one]
      simp only [k, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_self,
        zero_mul, add_zero]
      exact ha
    · have hsnd : (ZMod.chineseRemainder hcop (k : ZMod (m * n))).2 = (k : ZMod n) := by
        rw [map_natCast]; rfl
      rw [hsnd, map_one, Prod.snd_one]
      simp only [k, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_self,
        zero_mul, zero_add]
      exact hb
  have hz_m : zeta (m * n) ^ n = zeta m := by
    simp only [zeta, ← Complex.exp_nat_mul]
    congr 1
    have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [Nat.cast_mul]
    field_simp
  have hz_n : zeta (m * n) ^ m = zeta n := by
    simp only [zeta, ← Complex.exp_nat_mul]
    congr 1
    have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [Nat.cast_mul]
    field_simp
  have hkz : ((k * z.val : ℕ) : ZMod (m * n)) = z := by
    rw [Nat.cast_mul, hk_one, one_mul, ZMod.natCast_zmod_val]
  calc chi (m * n) z
      = chi (m * n) ((k * z.val : ℕ) : ZMod (m * n)) := by rw [hkz]
    _ = zeta (m * n) ^ (k * z.val) := chi_natCast _
    _ = zeta (m * n) ^ (n * ((a : ZMod m).val * z.val) + m * ((b : ZMod n).val * z.val)) := by
        congr 1; simp only [k]; ring
    _ = (zeta (m * n) ^ n) ^ ((a : ZMod m).val * z.val) *
        (zeta (m * n) ^ m) ^ ((b : ZMod n).val * z.val) := by
        rw [pow_add, pow_mul (zeta (m * n)) n, pow_mul (zeta (m * n)) m]
    _ = zeta m ^ ((a : ZMod m).val * z.val) * zeta n ^ ((b : ZMod n).val * z.val) := by
        rw [hz_m, hz_n]
    _ = chi m (((a : ZMod m).val * z.val : ℕ) : ZMod m) *
        chi n (((b : ZMod n).val * z.val : ℕ) : ZMod n) := by
        rw [chi_natCast, chi_natCast]
    _ = chi m ((a : ZMod m) * (ZMod.chineseRemainder hcop z).1) *
        chi n ((b : ZMod n) * (ZMod.chineseRemainder hcop z).2) := by
        have h1 : (z.val : ZMod m) = (ZMod.chineseRemainder hcop z).1 := by
          have := congr_arg Prod.fst (map_natCast (ZMod.chineseRemainder hcop) z.val)
          simpa [ZMod.natCast_zmod_val] using this.symm
        have h2 : (z.val : ZMod n) = (ZMod.chineseRemainder hcop z).2 := by
          have := congr_arg Prod.snd (map_natCast (ZMod.chineseRemainder hcop) z.val)
          simpa [ZMod.natCast_zmod_val] using this.symm
        simp [Nat.cast_mul, h1, h2]

lemma addOrderOf_crt {m n : ℕ} [NeZero m] [NeZero n] (hcop : Nat.Coprime m n)
    (u : ZMod (m * n)) :
    addOrderOf u = addOrderOf (ZMod.chineseRemainder hcop u).1 *
      addOrderOf (ZMod.chineseRemainder hcop u).2 := by
  let e := ZMod.chineseRemainder hcop
  have h1 : addOrderOf u = addOrderOf (e u) := (AddEquiv.addOrderOf_eq e.toAddEquiv u).symm
  rw [h1, Prod.addOrderOf]
  have hd1 : addOrderOf (e u).1 ∣ m := by
    have := addOrderOf_dvd_card (x := (e u).1)
    simpa [ZMod.card] using this
  have hd2 : addOrderOf (e u).2 ∣ n := by
    have := addOrderOf_dvd_card (x := (e u).2)
    simpa [ZMod.card] using this
  exact (hcop.coprime_dvd_left hd1 |>.coprime_dvd_right hd2).lcm_eq_mul

lemma addOrderOf_unit_mul {m : ℕ} (a : (ZMod m)ˣ) (u : ZMod m) :
    addOrderOf ((a : ZMod m) * u) = addOrderOf u := by
  let e : ZMod m ≃+ ZMod m :=
    { toFun := fun x => (a : ZMod m) * x
      invFun := fun x => (a⁻¹ : ZMod m) * x
      left_inv := fun x => by simp [← mul_assoc]
      right_inv := fun x => by simp [← mul_assoc]
      map_add' := fun x y => mul_add _ x y }
  exact AddEquiv.addOrderOf_eq e u

lemma eq_zero_of_addOrderOf_eq_one {G : Type*} [AddMonoid G] {x : G} (h : addOrderOf x = 1) :
    x = 0 := by
  have := ((addOrderOf_eq_iff (x := x) one_pos).mp h).1
  simpa using this

lemma addOrderOf_prime_of_ne_zero {p : ℕ} (hp : p.Prime) {v : ZMod p} (hv : v ≠ 0) :
    addOrderOf v = p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hdvd : addOrderOf v ∣ p := by
    have := addOrderOf_dvd_card (x := v)
    simpa [ZMod.card] using this
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | h2
  · exact absurd (eq_zero_of_addOrderOf_eq_one h1) hv
  · exact h2

def levelW {n p : ℕ} (hcop : Nat.Coprime n p) (w : ZMod (n * p) → ℤ)
    (j : ZMod p) (x : ZMod n) : ℤ :=
  w ((ZMod.chineseRemainder hcop).symm (x, j))

def projW {n p : ℕ} [NeZero p] (hcop : Nat.Coprime n p) (w : ZMod (n * p) → ℤ)
    (x : ZMod n) : ℤ :=
  ∑ j : ZMod p, levelW hcop w j x

lemma vanishesAt_proj_iff {n p d : ℕ} [NeZero n] (hp : p.Prime) (hcop : Nat.Coprime n p)
    (hd : d ∣ n) (w : ZMod (n * p) → ℤ) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    haveI : NeZero (n * p) := ⟨mul_ne_zero (NeZero.ne n) hp.ne_zero⟩
    VanishesAt (n * p) w d ↔ VanishesAt n (projW hcop w) d := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (n * p) := ⟨mul_ne_zero (NeZero.ne n) hp.ne_zero⟩
  obtain ⟨a, b, hsplit⟩ := crt_char_split (m := n) (n := p) hcop
  let e := ZMod.chineseRemainder hcop
  have hsum_eq : ∀ u : ZMod (n * p), (e u).2 = 0 →
      ∑ z : ZMod (n * p), (w z : ℂ) * chi (n * p) (u * z) =
        ∑ x : ZMod n, (projW hcop w x : ℂ) * chi n (((a : ZMod n) * (e u).1) * x) := by
    intro u hu2
    calc ∑ z : ZMod (n * p), (w z : ℂ) * chi (n * p) (u * z)
        = ∑ xy : ZMod n × ZMod p,
            (w (e.symm xy) : ℂ) * chi (n * p) (u * e.symm xy) :=
          (Equiv.sum_comp e.symm.toEquiv _).symm
      _ = ∑ x : ZMod n, ∑ j : ZMod p,
            (levelW hcop w j x : ℂ) * chi n (((a : ZMod n) * (e u).1) * x) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hsplit (u * e.symm (x, j))]
          change (levelW hcop w j x : ℂ) *
              (chi n ((a : ZMod n) * (e (u * e.symm (x, j))).1) *
               chi p ((b : ZMod p) * (e (u * e.symm (x, j))).2)) = _
          rw [map_mul, e.apply_symm_apply]
          simp only [Prod.fst_mul, Prod.snd_mul, hu2, zero_mul, mul_zero, chi_zero, mul_one, mul_assoc]
      _ = ∑ x : ZMod n, (projW hcop w x : ℂ) * chi n (((a : ZMod n) * (e u).1) * x) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [projW, Int.cast_sum, Finset.sum_mul]
  constructor
  · intro hvan u₁ hu₁
    let u := e.symm ((a⁻¹ : ZMod n) * u₁, 0)
    have heu : e u = ((a⁻¹ : ZMod n) * u₁, 0) := e.apply_symm_apply _
    have hu_ord : addOrderOf u = d := by
      rw [addOrderOf_crt hcop]
      change addOrderOf (e u).1 * addOrderOf (e u).2 = d
      rw [heu]
      simp [addOrderOf_unit_mul, hu₁]
    have h0 := hvan u hu_ord
    rw [hsum_eq u (by rw [heu])] at h0
    simpa [heu, ← mul_assoc] using h0
  · intro hvan u hu_ord
    have hord : d = addOrderOf (e u).1 * addOrderOf (e u).2 := by
      rw [← hu_ord]; exact addOrderOf_crt hcop u
    have hord2_dvd_p : addOrderOf (e u).2 ∣ p := by
      have := addOrderOf_dvd_card (x := (e u).2); simpa [ZMod.card] using this
    have hord2_dvd_d : addOrderOf (e u).2 ∣ d := ⟨addOrderOf (e u).1, by linarith⟩
    have hord2_one : addOrderOf (e u).2 = 1 := by
      rcases hp.eq_one_or_self_of_dvd _ hord2_dvd_p with h1 | hp'
      · exact h1
      · exfalso
        have hp_dvd_n : p ∣ n := dvd_trans (hp' ▸ hord2_dvd_d) hd
        exact hp.not_dvd_one (hcop.symm.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hp_dvd_n)
    have hu2 : (e u).2 = 0 := eq_zero_of_addOrderOf_eq_one hord2_one
    have hu1_ord : addOrderOf ((a : ZMod n) * (e u).1) = d := by
      rw [addOrderOf_unit_mul]
      rw [hord2_one, mul_one] at hord
      exact hord.symm
    rw [hsum_eq u hu2]
    exact hvan _ hu1_ord

lemma vanishesAt_mul_prime_iff {n p d : ℕ} [NeZero n] (hp : p.Prime) (hcop : Nat.Coprime n p)
    (_hd : d ∣ n) (w : ZMod (n * p) → ℤ) :
    haveI : NeZero (n * p) := ⟨mul_ne_zero (NeZero.ne n) hp.ne_zero⟩
    VanishesAt (n * p) w (d * p) ↔
      ∀ j₁ j₂ : ZMod p, VanishesAt n (fun x => levelW hcop w j₁ x - levelW hcop w j₂ x) d := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (n * p) := ⟨mul_ne_zero (NeZero.ne n) hp.ne_zero⟩
  obtain ⟨a, b, hsplit⟩ := crt_char_split (m := n) (n := p) hcop
  let e := ZMod.chineseRemainder hcop
  have hsum_eq : ∀ u : ZMod (n * p),
      ∑ z : ZMod (n * p), (w z : ℂ) * chi (n * p) (u * z) =
        ∑ j : ZMod p,
          (∑ x : ZMod n, (levelW hcop w j x : ℂ) * chi n (((a : ZMod n) * (e u).1) * x)) *
            chi p (((b : ZMod p) * (e u).2) * j) := by
    intro u
    calc ∑ z : ZMod (n * p), (w z : ℂ) * chi (n * p) (u * z)
        = ∑ xy : ZMod n × ZMod p, (w (e.symm xy) : ℂ) * chi (n * p) (u * e.symm xy) :=
          (Equiv.sum_comp e.symm.toEquiv _).symm
      _ = ∑ j : ZMod p, ∑ x : ZMod n,
            (levelW hcop w j x : ℂ) * chi n (((a : ZMod n) * (e u).1) * x) *
              chi p (((b : ZMod p) * (e u).2) * j) := by
          rw [Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
          rw [hsplit (u * e.symm (x, j))]
          change (levelW hcop w j x : ℂ) *
              (chi n ((a : ZMod n) * (e (u * e.symm (x, j))).1) *
               chi p ((b : ZMod p) * (e (u * e.symm (x, j))).2)) = _
          rw [map_mul, e.apply_symm_apply]
          simp only [Prod.fst_mul, Prod.snd_mul, mul_assoc]
      _ = ∑ j : ZMod p,
            (∑ x : ZMod n, (levelW hcop w j x : ℂ) * chi n (((a : ZMod n) * (e u).1) * x)) *
              chi p (((b : ZMod p) * (e u).2) * j) := by
          refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
  constructor
  · intro hvan j₁ j₂ u₁ hu₁
    let f : ZMod p → ℂ := fun j => ∑ x : ZMod n, (levelW hcop w j x : ℂ) * chi n (u₁ * x)
    have hf : ∀ v : ZMod p, v ≠ 0 → ∑ j : ZMod p, f j * chi p (v * j) = 0 := by
      intro v hv
      let u := e.symm ((a⁻¹ : ZMod n) * u₁, (b⁻¹ : ZMod p) * v)
      have heu : e u = ((a⁻¹ : ZMod n) * u₁, (b⁻¹ : ZMod p) * v) := e.apply_symm_apply _
      have hv_ord : addOrderOf v = p := addOrderOf_prime_of_ne_zero hp hv
      have hu_ord : addOrderOf u = d * p := by
        rw [addOrderOf_crt hcop]
        change addOrderOf (e u).1 * addOrderOf (e u).2 = d * p
        rw [heu]
        simp [addOrderOf_unit_mul, hu₁, hv_ord]
      have h0 := hvan u hu_ord
      rw [hsum_eq u] at h0
      simpa [f, heu, ← mul_assoc] using h0
    have hconst := fourier_inversion_const f hf j₁ j₂
    simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hconst
  · intro hdiff u hu_ord
    have hord : d * p = addOrderOf (e u).1 * addOrderOf (e u).2 := by
      rw [← hu_ord]; exact addOrderOf_crt hcop u
    have hord1_dvd_n : addOrderOf (e u).1 ∣ n := by
      have := addOrderOf_dvd_card (x := (e u).1); simpa [ZMod.card] using this
    have hord2_dvd_p : addOrderOf (e u).2 ∣ p := by
      have := addOrderOf_dvd_card (x := (e u).2); simpa [ZMod.card] using this
    have hord2_eq : addOrderOf (e u).2 = p := by
      rcases hp.eq_one_or_self_of_dvd _ hord2_dvd_p with h1 | h2
      · exfalso
        rw [h1, mul_one] at hord
        have hp_dvd_n : p ∣ n := dvd_trans ⟨d, by linarith⟩ hord1_dvd_n
        exact hp.not_dvd_one (hcop.symm.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hp_dvd_n)
      · exact h2
    have hu2_ne : (e u).2 ≠ 0 := by
      intro h0
      rw [h0, addOrderOf_zero] at hord2_eq
      exact hp.ne_one hord2_eq.symm
    have hbu2_ne : (b : ZMod p) * (e u).2 ≠ 0 := by
      intro h0
      have := congr_arg ((b⁻¹ : ZMod p) * ·) h0
      simp [← mul_assoc] at this
      exact hu2_ne this
    have hu1_ord : addOrderOf ((a : ZMod n) * (e u).1) = d := by
      rw [addOrderOf_unit_mul]
      rw [hord2_eq] at hord
      exact Nat.eq_of_mul_eq_mul_right hp.pos hord.symm
    rw [hsum_eq u]
    let c : ℂ := ∑ x : ZMod n, (levelW hcop w 0 x : ℂ) * chi n (((a : ZMod n) * (e u).1) * x)
    have hconst : ∀ j : ZMod p,
        ∑ x : ZMod n, (levelW hcop w j x : ℂ) * chi n (((a : ZMod n) * (e u).1) * x) = c := by
      intro j
      have h0 := hdiff j 0 _ hu1_ord
      simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib] at h0
      exact sub_eq_zero.mp h0
    simp_rw [hconst]
    rw [← Finset.mul_sum]
    have hsum0 : ∑ j : ZMod p, chi p (((b : ZMod p) * (e u).2) * j) = 0 := by
      have : ∑ j : ZMod p, chi p (((b : ZMod p) * (e u).2) * j) =
          ∑ j : ZMod p, chi p (j * ((b : ZMod p) * (e u).2)) :=
        Finset.sum_congr rfl fun j _ => by rw [mul_comm]
      rw [this, sum_chi_mul, if_neg hbu2_ne]
    rw [hsum0, mul_zero]

/-- Somlai's Lemma 2.2 (levelwise cube rule), proved directly via 1-prime DFI. -/
lemma levelwise_vanishesAt {n p d : ℕ} [NeZero n] (hp : p.Prime) (hcop : Nat.Coprime n p)
    (hd : d ∣ n) (w : ZMod (n * p) → ℤ)
    (hdp : haveI : NeZero (n * p) := ⟨mul_ne_zero (NeZero.ne n) hp.ne_zero⟩
           VanishesAt (n * p) w (d * p))
    (hdv : haveI : NeZero (n * p) := ⟨mul_ne_zero (NeZero.ne n) hp.ne_zero⟩
           VanishesAt (n * p) w d) :
    ∀ j : ZMod p, VanishesAt n (levelW hcop w j) d := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (n * p) := ⟨mul_ne_zero (NeZero.ne n) hp.ne_zero⟩
  have hdiff := (vanishesAt_mul_prime_iff hp hcop hd w).mp hdp
  have hproj := (vanishesAt_proj_iff hp hcop hd w).mp hdv
  intro j u hu
  have hconst : ∀ j' : ZMod p,
      ∑ x : ZMod n, (levelW hcop w j' x : ℂ) * chi n (u * x) =
      ∑ x : ZMod n, (levelW hcop w j x : ℂ) * chi n (u * x) := by
    intro j'
    have h0 := hdiff j' j u hu
    simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib] at h0
    exact sub_eq_zero.mp h0
  have hsum : (p : ℂ) * (∑ x : ZMod n, (levelW hcop w j x : ℂ) * chi n (u * x)) = 0 := by
    calc (p : ℂ) * (∑ x : ZMod n, (levelW hcop w j x : ℂ) * chi n (u * x))
        = ∑ _j' : ZMod p, ∑ x : ZMod n, (levelW hcop w j x : ℂ) * chi n (u * x) := by
          simp [ZMod.card]
      _ = ∑ j' : ZMod p, ∑ x : ZMod n, (levelW hcop w j' x : ℂ) * chi n (u * x) :=
          Finset.sum_congr rfl fun j' _ => (hconst j').symm
      _ = ∑ x : ZMod n, (projW hcop w x : ℂ) * chi n (u * x) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [projW, Int.cast_sum, Finset.sum_mul]
      _ = 0 := hproj u hu
  exact (mul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr hp.ne_zero)

/-! ### Section 5: Projection to Divisors, Recursive Square-Free Cube Rule, and Laba-Marshall Bound -/

def projDiv {n d : ℕ} (hd : d ∣ n) [NeZero n] (w : ZMod n → ℤ) (y : ZMod d) : ℤ :=
  ∑ x ∈ Finset.univ.filter (fun x : ZMod n => ZMod.castHom hd (ZMod d) x = y), w x

lemma sum_projDiv {n d : ℕ} (hd : d ∣ n) [NeZero n] [NeZero d] (w : ZMod n → ℤ) :
    ∑ y : ZMod d, projDiv hd w y = ∑ x : ZMod n, w x := by
  simp only [projDiv]
  rw [← Finset.sum_biUnion]
  · congr 1
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, exists_eq']
  · intro y₁ _ y₂ _ hne
    refine Finset.disjoint_left.mpr fun x h1 h2 => hne ?_
    rw [Finset.mem_filter] at h1 h2
    exact h1.2.symm.trans h2.2

lemma vanishesAt_projDiv_iff {n d : ℕ} [NeZero n] (hd : d ∣ n) (w : ZMod n → ℤ) :
    haveI : NeZero d := ⟨fun h0 => NeZero.ne n (by rw [h0, zero_dvd_iff] at hd; exact hd)⟩
    VanishesAt n w d ↔ VanishesAt d (projDiv hd w) d := by
  have hn : n ≠ 0 := NeZero.ne n
  have hd_ne : d ≠ 0 := fun h0 => hn (by rw [h0, zero_dvd_iff] at hd; exact hd)
  have : NeZero d := ⟨hd_ne⟩
  let m := n / d
  have hmd : m * d = n := Nat.div_mul_cancel hd
  have hm_ne : m ≠ 0 := fun h0 => hn (by rw [h0, zero_mul] at hmd; exact hmd.symm)
  have hz : zeta n ^ m = zeta d := by
    simp only [zeta, ← Complex.exp_nat_mul]
    congr 1
    have hn_eq : (n : ℂ) = (m : ℂ) * (d : ℂ) := by exact_mod_cast hmd.symm
    have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
    have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_ne
    rw [hn_eq]
    field_simp
  have hchar : ∀ (v : ZMod d) (x : ZMod n),
      chi n (((m : ZMod n) * (v.val : ZMod n)) * x) = chi d (v * ZMod.castHom hd (ZMod d) x) := by
    intro v x
    calc chi n (((m : ZMod n) * (v.val : ZMod n)) * x)
        = chi n (((m * (v.val * x.val) : ℕ) : ZMod n)) := by
            congr 1; simp [Nat.cast_mul, mul_assoc]
      _ = zeta n ^ (m * (v.val * x.val)) := chi_natCast _
      _ = (zeta n ^ m) ^ (v.val * x.val) := pow_mul _ _ _
      _ = zeta d ^ (v.val * x.val) := by rw [hz]
      _ = chi d (((v.val * x.val : ℕ) : ZMod d)) := (chi_natCast _).symm
      _ = chi d (v * ZMod.castHom hd (ZMod d) x) := by
          have hx : (x.val : ZMod d) = ZMod.castHom hd (ZMod d) x := by
            rw [← map_natCast (ZMod.castHom hd (ZMod d)), ZMod.natCast_zmod_val]
          simp [Nat.cast_mul, hx]
  have hsum_eq : ∀ v : ZMod d,
      ∑ x : ZMod n, (w x : ℂ) * chi n (((m : ZMod n) * (v.val : ZMod n)) * x) =
        ∑ y : ZMod d, (projDiv hd w y : ℂ) * chi d (v * y) := by
    intro v
    calc ∑ x : ZMod n, (w x : ℂ) * chi n (((m : ZMod n) * (v.val : ZMod n)) * x)
        = ∑ x : ZMod n, (w x : ℂ) * chi d (v * ZMod.castHom hd (ZMod d) x) :=
          Finset.sum_congr rfl fun x _ => by rw [hchar]
      _ = ∑ y : ZMod d, ∑ x ∈ Finset.univ.filter (fun x : ZMod n => ZMod.castHom hd (ZMod d) x = y),
            (w x : ℂ) * chi d (v * ZMod.castHom hd (ZMod d) x) := by
          rw [← Finset.sum_biUnion]
          · congr 1
            ext x
            simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, exists_eq']
          · intro y₁ _ y₂ _ hne
            refine Finset.disjoint_left.mpr fun x h1 h2 => hne ?_
            rw [Finset.mem_filter] at h1 h2; exact h1.2.symm.trans h2.2
      _ = ∑ y : ZMod d, (projDiv hd w y : ℂ) * chi d (v * y) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [projDiv, Int.cast_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [(Finset.mem_filter.mp hx).2]
  constructor
  · intro hvan v hv_ord
    let u : ZMod n := (m : ZMod n) * (v.val : ZMod n)
    have hu_ord : addOrderOf u = d := by
      have hv_cop : d.Coprime v.val := by
        have h1 : addOrderOf v = d / d.gcd v.val := by
          conv_lhs => rw [← ZMod.natCast_zmod_val v]
          exact ZMod.addOrderOf_coe v.val hd_ne
        rw [hv_ord] at h1
        have hmul_g := Nat.div_mul_cancel (Nat.gcd_dvd_left d v.val)
        rw [← h1] at hmul_g
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd_ne) (hmul_g.trans (mul_one d).symm)
      have h2 : addOrderOf u = n / n.gcd (m * v.val) := by
        have hu_eq : u = ((m * v.val : ℕ) : ZMod n) := by simp [u, Nat.cast_mul]
        rw [hu_eq]
        exact ZMod.addOrderOf_coe (m * v.val) hn
      rw [h2, ← hmd, Nat.gcd_mul_left, hv_cop.gcd_eq_one, mul_one,
        Nat.mul_div_cancel_left d (Nat.pos_of_ne_zero hm_ne)]
    rw [← hsum_eq v]
    exact hvan u hu_ord
  · intro hvan u hu_ord
    have hg : n.gcd u.val = m := by
      have h1 : addOrderOf u = n / n.gcd u.val := by
        conv_lhs => rw [← ZMod.natCast_zmod_val u]
        exact ZMod.addOrderOf_coe u.val hn
      rw [hu_ord] at h1
      have hmul_g := Nat.div_mul_cancel (Nat.gcd_dvd_left n u.val)
      rw [← h1] at hmul_g
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd_ne) (hmul_g.trans (mul_comm m d ▸ hmd).symm)
    have hm_dvd_u : m ∣ u.val := hg ▸ Nat.gcd_dvd_right n u.val
    let k := u.val / m
    have hk_lt : k < d := by
      have hu_lt : u.val < m * d := hmd.symm ▸ ZMod.val_lt u
      exact Nat.div_lt_of_lt_mul hu_lt
    let v : ZMod d := (k : ZMod d)
    have hv_val : v.val = k := ZMod.val_cast_of_lt hk_lt
    have hu_eq : u = (m : ZMod n) * (v.val : ZMod n) := by
      rw [hv_val, ← Nat.cast_mul, Nat.mul_div_cancel' hm_dvd_u, ZMod.natCast_zmod_val]
    have hv_ord : addOrderOf v = d := by
      have h1 : addOrderOf v = d / d.gcd k := ZMod.addOrderOf_coe k hd_ne
      have hcop : d.gcd k = 1 := by
        have hmul_gcd : m * d.gcd k = m := by
          rw [← Nat.gcd_mul_left, hmd, Nat.mul_div_cancel' hm_dvd_u, hg]
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm_ne) (hmul_gcd.trans (mul_one m).symm)
      rw [h1, hcop, Nat.div_one]
    rw [hu_eq, hsum_eq v]
    exact hvan v hv_ord

/-- Right-associated product of a list of primes, matching `n * q` directly for CRT. -/
def rprod : List ℕ → ℕ
  | [] => 1
  | q :: L' => rprod L' * q

lemma rprod_ne_zero {L : List ℕ} (hprimes : ∀ q ∈ L, q.Prime) : rprod L ≠ 0 := by
  induction L with
  | nil => simp [rprod]
  | cons q L' ih =>
    simp only [rprod]
    exact mul_ne_zero (ih fun r hr => hprimes r (List.mem_cons_of_mem q hr))
      (hprimes q (List.mem_cons_self ..)).ne_zero

lemma coprime_rprod {L : List ℕ} {q : ℕ} (hq : q.Prime) (hnot : q ∉ L)
    (hprimes : ∀ r ∈ L, r.Prime) : Nat.Coprime (rprod L) q := by
  induction L with
  | nil => simp [rprod]
  | cons r L' ih =>
    simp only [rprod]
    have hrp : r.Prime := hprimes r (List.mem_cons_self ..)
    have hqr : q ≠ r := fun h => hnot (h ▸ List.mem_cons_self ..)
    have hcop_r : Nat.Coprime r q :=
      (hq.coprime_iff_not_dvd.mpr fun hdvd =>
        hqr ((Nat.prime_dvd_prime_iff_eq hq hrp).mp hdvd)).symm
    exact (ih (fun h => hnot (List.mem_cons_of_mem r h))
      (fun s hs => hprimes s (List.mem_cons_of_mem r hs))).mul_left hcop_r

/-- Recursive definition of a square-free cuboid over a list of distinct primes `L`. -/
def IsCuboid : (L : List ℕ) → (ZMod (rprod L) → ℤ) → Prop
  | [], δ => δ = fun _ => 1
  | q :: L', δ =>
    ∃ (hcop : Nat.Coprime (rprod L') q) (a b : ZMod q) (δ' : ZMod (rprod L') → ℤ),
      a ≠ b ∧ IsCuboid L' δ' ∧
      ∀ z : ZMod (rprod L' * q),
        δ z = if (ZMod.chineseRemainder hcop z).2 = a then δ' (ZMod.chineseRemainder hcop z).1
              else if (ZMod.chineseRemainder hcop z).2 = b then -(δ' (ZMod.chineseRemainder hcop z).1)
              else 0

lemma isCuboid_abs_le_one : ∀ (L : List ℕ) (δ : ZMod (rprod L) → ℤ),
    IsCuboid L δ → ∀ z : ZMod (rprod L), |δ z| ≤ 1 := by
  intro L
  induction L with
  | nil =>
    intro δ hδ z
    rw [hδ]
    simp
  | cons q L' ih =>
    intro δ hδ z
    rcases hδ with ⟨hcop, a, b, δ', _, hδ', hval⟩
    rw [hval z]
    split_ifs
    · exact ih δ' hδ' _
    · rw [abs_neg]; exact ih δ' hδ' _
    · simp

lemma dvd_rprod_of_mem : ∀ {L : List ℕ} {q : ℕ}, q ∈ L → q ∣ rprod L
  | [], _, h => absurd h List.not_mem_nil
  | r :: t, q, h => by
    simp only [rprod]
    rcases List.mem_cons.mp h with rfl | ht
    · exact dvd_mul_left _ _
    · exact dvd_mul_of_dvd_left (dvd_rprod_of_mem ht) _

lemma cube_rule_list : ∀ (L : List ℕ) (_ : L.Nodup) (hprimes : ∀ q ∈ L, q.Prime),
    haveI : NeZero (rprod L) := ⟨rprod_ne_zero hprimes⟩
    ∀ w : ZMod (rprod L) → ℤ,
      VanishesAt (rprod L) w (rprod L) ↔
        ∀ δ : ZMod (rprod L) → ℤ, IsCuboid L δ → ∑ z : ZMod (rprod L), w z * δ z = 0 := by
  intro L
  induction L with
  | nil =>
    intro _ _ w
    let w1 : ZMod 1 → ℤ := w
    change VanishesAt 1 w1 1 ↔ ∀ δ : ZMod 1 → ℤ, (δ = fun _ => 1) → ∑ z : ZMod 1, w1 z * δ z = 0
    constructor
    · intro hvan δ hδ
      subst hδ
      have h0 : ∑ x : ZMod 1, (w1 x : ℂ) * chi 1 (0 * x) = 0 := hvan 0 addOrderOf_zero
      rw [Finset.sum_eq_single (0 : ZMod 1) (fun x _ hx => absurd (Subsingleton.elim x 0) hx)
        (fun h => absurd (Finset.mem_univ _) h)] at h0
      simp only [mul_zero, chi_zero, mul_one, Int.cast_eq_zero] at h0
      rw [Finset.sum_eq_single (0 : ZMod 1) (fun x _ hx => absurd (Subsingleton.elim x 0) hx)
        (fun h => absurd (Finset.mem_univ _) h)]
      simpa using h0
    · intro hcub u _
      have h0 : ∑ z : ZMod 1, w1 z * (1 : ℤ) = 0 := hcub (fun _ => 1) rfl
      rw [Finset.sum_eq_single (0 : ZMod 1) (fun x _ hx => absurd (Subsingleton.elim x 0) hx)
        (fun h => absurd (Finset.mem_univ _) h), mul_one] at h0
      rw [Finset.sum_eq_single (0 : ZMod 1) (fun x _ hx => absurd (Subsingleton.elim x 0) hx)
        (fun h => absurd (Finset.mem_univ _) h), h0]
      simp
  | cons q L' ih =>
    intro hnodup hprimes w
    rw [List.nodup_cons] at hnodup
    have hq_prime : q.Prime := hprimes q (List.mem_cons_self ..)
    have hL'_primes : ∀ r ∈ L', r.Prime := fun r hr => hprimes r (List.mem_cons_of_mem q hr)
    have hL'_ne : rprod L' ≠ 0 := rprod_ne_zero hL'_primes
    have : NeZero (rprod L') := ⟨hL'_ne⟩
    have : NeZero q := ⟨hq_prime.ne_zero⟩
    have : NeZero (rprod L' * q) := ⟨mul_ne_zero hL'_ne hq_prime.ne_zero⟩
    have hcop : Nat.Coprime (rprod L') q := coprime_rprod hq_prime hnodup.1 hL'_primes
    change VanishesAt (rprod L' * q) w (rprod L' * q) ↔
      ∀ δ : ZMod (rprod L' * q) → ℤ, IsCuboid (q :: L') δ → ∑ z : ZMod (rprod L' * q), w z * δ z = 0
    rw [vanishesAt_mul_prime_iff hq_prime hcop (dvd_refl (rprod L')) w]
    have hsum_cub : ∀ (a b : ZMod q) (δ' : ZMod (rprod L') → ℤ) (δ : ZMod (rprod L' * q) → ℤ),
        (∀ z, δ z = if (ZMod.chineseRemainder hcop z).2 = a then δ' (ZMod.chineseRemainder hcop z).1
                    else if (ZMod.chineseRemainder hcop z).2 = b then -(δ' (ZMod.chineseRemainder hcop z).1)
                    else 0) →
        a ≠ b →
        ∑ z : ZMod (rprod L' * q), w z * δ z =
          ∑ x : ZMod (rprod L'), (levelW hcop w a x - levelW hcop w b x) * δ' x := by
      intro a b δ' δ hval hab
      calc ∑ z : ZMod (rprod L' * q), w z * δ z
          = ∑ xj : ZMod (rprod L') × ZMod q,
              w ((ZMod.chineseRemainder hcop).symm xj) * δ ((ZMod.chineseRemainder hcop).symm xj) :=
            (Equiv.sum_comp (ZMod.chineseRemainder hcop).symm.toEquiv _).symm
        _ = ∑ x : ZMod (rprod L'), ∑ c : ZMod q,
              w ((ZMod.chineseRemainder hcop).symm (x, c)) *
                (if c = a then δ' x else if c = b then -(δ' x) else 0) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun c _ => ?_
            rw [hval, (ZMod.chineseRemainder hcop).apply_symm_apply]
        _ = ∑ x : ZMod (rprod L'), (levelW hcop w a x - levelW hcop w b x) * δ' x := by
            refine Finset.sum_congr rfl fun x _ => ?_
            have h2 : ∑ c : ZMod q,
                w ((ZMod.chineseRemainder hcop).symm (x, c)) *
                  (if c = a then δ' x else if c = b then -(δ' x) else 0) =
                w ((ZMod.chineseRemainder hcop).symm (x, a)) * δ' x +
                w ((ZMod.chineseRemainder hcop).symm (x, b)) * (-(δ' x)) := by
              rw [← Finset.sum_subset (s₁ := {a, b}) (Finset.subset_univ _)]
              · rw [Finset.sum_pair hab]
                simp [hab.symm]
              · intro c _ hc
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
                simp [hc.1, hc.2]
            rw [h2]
            simp only [levelW]
            ring
    constructor
    · intro hdiff δ hδ
      rcases hδ with ⟨hcop', a, b, δ', hab, hδ', hval⟩
      have hcop_eq : hcop' = hcop := Subsingleton.elim _ _
      subst hcop_eq
      rw [hsum_cub a b δ' δ hval hab]
      exact (ih hnodup.2 hL'_primes _).mp (hdiff a b) δ' hδ'
    · intro hcub a b
      by_cases hab : a = b
      · subst hab
        intro u _
        simp
      · refine (ih hnodup.2 hL'_primes _).mpr fun δ' hδ' => ?_
        let δ : ZMod (rprod L' * q) → ℤ := fun z =>
          if (ZMod.chineseRemainder hcop z).2 = a then δ' (ZMod.chineseRemainder hcop z).1
          else if (ZMod.chineseRemainder hcop z).2 = b then -(δ' (ZMod.chineseRemainder hcop z).1)
          else 0
        rw [← hsum_cub a b δ' δ (fun _ => rfl) hab]
        exact hcub δ ⟨hcop, a, b, δ', hab, hδ', fun _ => rfl⟩

lemma exists_distinct_prime_list : ∀ d : ℕ, d ≠ 0 → Squarefree d →
    ∃ L : List ℕ, L.Nodup ∧ (∀ q ∈ L, q.Prime) ∧ rprod L = d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hsq
    by_cases hd1 : d = 1
    · exact ⟨[], List.nodup_nil, by simp, by simp [rprod, hd1]⟩
    · let q := d.minFac
      have hq : q.Prime := Nat.minFac_prime hd1
      have hqd : q ∣ d := Nat.minFac_dvd d
      let d' := d / q
      have hd'_lt : d' < d := Nat.div_lt_self (Nat.pos_of_ne_zero hd) hq.one_lt
      have hd_eq : d' * q = d := Nat.div_mul_cancel hqd
      have hd'_ne : d' ≠ 0 := fun h0 => hd (by rw [h0, zero_mul] at hd_eq; exact hd_eq.symm)
      have hsq' : Squarefree d' := hsq.squarefree_of_dvd ⟨q, hd_eq.symm⟩
      obtain ⟨L', hnodup', hprimes', hprod'⟩ := ih d' hd'_lt hd'_ne hsq'
      have hq_not : q ∉ L' := by
        intro hmem
        have hq_dvd_d' : q ∣ d' := hprod' ▸ dvd_rprod_of_mem hmem
        have hunit : IsUnit q := hsq q (hd_eq ▸ mul_dvd_mul hq_dvd_d' (dvd_refl q))
        exact hq.ne_one (Nat.isUnit_iff.mp hunit)
      refine ⟨q :: L', List.nodup_cons.mpr ⟨hq_not, hnodup'⟩, ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact hq
        · exact hprimes' r hr'
      · simp only [rprod, hprod', hd_eq]

/-- Corollary 2.2 (Laba-Marshall bound): for square-free `n`, prime `p ∤ n`, `d ∣ n`,
if `w ≥ 0` vanishes at `d * p` but not at `d`, then `p ≤ ∑ w`. -/
lemma laba_marshall_bound {n p d : ℕ} [NeZero n] (hsq : Squarefree n)
    (hp : p.Prime) (hcop : Nat.Coprime n p) (hd : d ∣ n)
    (w : ZMod (n * p) → ℤ) (hw : ∀ z, 0 ≤ w z)
    (hdp : haveI : NeZero (n * p) := ⟨mul_ne_zero (NeZero.ne n) hp.ne_zero⟩
           VanishesAt (n * p) w (d * p))
    (hnd : haveI : NeZero (n * p) := ⟨mul_ne_zero (NeZero.ne n) hp.ne_zero⟩
           ¬ VanishesAt (n * p) w d) :
    haveI : NeZero (n * p) := ⟨mul_ne_zero (NeZero.ne n) hp.ne_zero⟩
    (p : ℤ) ≤ ∑ z : ZMod (n * p), w z := by
  have hd_ne : d ≠ 0 := fun h0 => NeZero.ne n (by rw [h0, zero_dvd_iff] at hd; exact hd)
  obtain ⟨L, hnodup, hprimes, hprod⟩ := exists_distinct_prime_list d hd_ne (hsq.squarefree_of_dvd hd)
  subst hprod
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (n * p) := ⟨mul_ne_zero (NeZero.ne n) hp.ne_zero⟩
  have : NeZero (rprod L) := ⟨rprod_ne_zero hprimes⟩
  have hproj_not : ¬ VanishesAt (rprod L) (projDiv hd (projW hcop w)) (rprod L) := by
    intro h
    exact hnd ((vanishesAt_proj_iff hp hcop hd w).mpr ((vanishesAt_projDiv_iff hd _).mpr h))
  have hdiff := (vanishesAt_mul_prime_iff hp hcop hd w).mp hdp
  have hex : ∃ δ : ZMod (rprod L) → ℤ, IsCuboid L δ ∧
      ∑ y : ZMod (rprod L), projDiv hd (projW hcop w) y * δ y ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hproj_not ((cube_rule_list L hnodup hprimes _).mpr hall)
  rcases hex with ⟨δ, hδ_cub, hS_ne⟩
  have hδ_abs : ∀ y, |δ y| ≤ 1 := isCuboid_abs_le_one L δ hδ_cub
  let c : ZMod p → ℤ := fun j => ∑ y : ZMod (rprod L), projDiv hd (levelW hcop w j) y * δ y
  have hc_const : ∀ j : ZMod p, c j = c 0 := by
    intro j
    have hv := (vanishesAt_projDiv_iff hd _).mp (hdiff j 0)
    have h0 := (cube_rule_list L hnodup hprimes _).mp hv δ hδ_cub
    have hlin : ∀ y : ZMod (rprod L),
        projDiv hd (fun x => levelW hcop w j x - levelW hcop w 0 x) y =
          projDiv hd (levelW hcop w j) y - projDiv hd (levelW hcop w 0) y := by
      intro y
      simp only [projDiv, Finset.sum_sub_distrib]
    simp_rw [hlin, sub_mul, Finset.sum_sub_distrib] at h0
    exact sub_eq_zero.mp h0
  have hS_eq : ∑ y : ZMod (rprod L), projDiv hd (projW hcop w) y * δ y = (p : ℤ) * c 0 := by
    have hlin : ∀ y : ZMod (rprod L),
        projDiv hd (projW hcop w) y = ∑ j : ZMod p, projDiv hd (levelW hcop w j) y := by
      intro y
      simp only [projDiv, projW]
      rw [Finset.sum_comm]
    calc ∑ y : ZMod (rprod L), projDiv hd (projW hcop w) y * δ y
        = ∑ y : ZMod (rprod L), ∑ j : ZMod p, projDiv hd (levelW hcop w j) y * δ y := by
          refine Finset.sum_congr rfl fun y _ => by rw [hlin y, Finset.sum_mul]
      _ = ∑ j : ZMod p, c j := Finset.sum_comm
      _ = ∑ _j : ZMod p, c 0 := Finset.sum_congr rfl fun j _ => hc_const j
      _ = (p : ℤ) * c 0 := by simp [ZMod.card]
  have hc0_ne : c 0 ≠ 0 := by
    intro h0
    rw [hS_eq, h0, mul_zero] at hS_ne
    exact hS_ne rfl
  have hp_le_abs : (p : ℤ) ≤ |∑ y : ZMod (rprod L), projDiv hd (projW hcop w) y * δ y| := by
    rw [hS_eq, abs_mul, Nat.abs_cast]
    have h1 : (1 : ℤ) ≤ |c 0| := Int.one_le_abs hc0_ne
    nlinarith
  have hproj_nonneg : ∀ y : ZMod (rprod L), 0 ≤ projDiv hd (projW hcop w) y := fun y =>
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun j _ => hw _
  have habs_le_sum : |∑ y : ZMod (rprod L), projDiv hd (projW hcop w) y * δ y| ≤
      ∑ y : ZMod (rprod L), projDiv hd (projW hcop w) y := by
    calc |∑ y : ZMod (rprod L), projDiv hd (projW hcop w) y * δ y|
        ≤ ∑ y : ZMod (rprod L), |projDiv hd (projW hcop w) y * δ y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y : ZMod (rprod L), projDiv hd (projW hcop w) y := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [abs_mul, abs_of_nonneg (hproj_nonneg y)]
          exact mul_le_of_le_one_right (hproj_nonneg y) (hδ_abs y)
  have hsum_total : ∑ y : ZMod (rprod L), projDiv hd (projW hcop w) y = ∑ z : ZMod (n * p), w z := by
    rw [sum_projDiv hd]
    calc ∑ x : ZMod n, projW hcop w x
        = ∑ x : ZMod n, ∑ j : ZMod p, w ((ZMod.chineseRemainder hcop).symm (x, j)) := rfl
      _ = ∑ xj : ZMod n × ZMod p, w ((ZMod.chineseRemainder hcop).symm xj) :=
          (Fintype.sum_prod_type (fun xj : ZMod n × ZMod p => w ((ZMod.chineseRemainder hcop).symm xj))).symm
      _ = ∑ z : ZMod (n * p), w z :=
          Fintype.sum_equiv (ZMod.chineseRemainder hcop).symm.toEquiv _ _ (fun _ => rfl)
  linarith

/-! ### Section 6: Somlai's Inductive Step (Theorem 1.1) and Main Theorem (Theorem 1.2) -/

def ST (n : ℕ) : Prop := ∀ A : Finset (ZMod n), Spectral A → Tiles A

def indW {N : ℕ} (X : Finset (ZMod N)) (z : ZMod N) : ℤ :=
  if z ∈ X then 1 else 0

lemma sum_indW_chi {N : ℕ} [NeZero N] (X : Finset (ZMod N)) (u : ZMod N) :
    ∑ z : ZMod N, (indW X z : ℂ) * chi N (u * z) = ∑ z ∈ X, chi N (u * z) := by
  have hpt : ∀ z : ZMod N, (indW X z : ℂ) * chi N (u * z) = if z ∈ X then chi N (u * z) else 0 := by
    intro z
    simp only [indW]
    split_ifs <;> simp
  simp_rw [hpt]
  rw [← Finset.sum_filter]
  congr 1
  ext z
  simp

lemma sum_indW_card {N : ℕ} [NeZero N] (X : Finset (ZMod N)) :
    ∑ z : ZMod N, indW X z = (X.card : ℤ) := by
  simp only [indW, Finset.sum_boole]
  have hfilt : (Finset.univ : Finset (ZMod N)).filter (fun z => z ∈ X) = X := by
    ext z; simp
  rw [hfilt]

def levelSet {n p : ℕ} [NeZero n] (hcop : Nat.Coprime n p)
    (X : Finset (ZMod (n * p))) (j : ZMod p) : Finset (ZMod n) :=
  Finset.univ.filter fun x : ZMod n => (ZMod.chineseRemainder hcop).symm (x, j) ∈ X

lemma levelW_indW_eq {n p : ℕ} [NeZero n] (hcop : Nat.Coprime n p)
    (X : Finset (ZMod (n * p))) (j : ZMod p) (x : ZMod n) :
    levelW hcop (indW X) j x = indW (levelSet hcop X j) x := by
  simp only [levelW, indW, levelSet, Finset.mem_filter, Finset.mem_univ, true_and]

lemma sum_levelSet_card {n p : ℕ} [NeZero n] [NeZero p] (hcop : Nat.Coprime n p)
    (X : Finset (ZMod (n * p))) :
    ∑ j : ZMod p, (levelSet hcop X j).card = X.card := by
  have : NeZero (n * p) := ⟨mul_ne_zero (NeZero.ne n) (NeZero.ne p)⟩
  have h1 : ∑ j : ZMod p, ((levelSet hcop X j).card : ℤ) = (X.card : ℤ) := by
    calc ∑ j : ZMod p, ((levelSet hcop X j).card : ℤ)
        = ∑ j : ZMod p, ∑ x : ZMod n, indW (levelSet hcop X j) x := by
          refine Finset.sum_congr rfl fun j _ => (sum_indW_card _).symm
      _ = ∑ j : ZMod p, ∑ x : ZMod n, indW X ((ZMod.chineseRemainder hcop).symm (x, j)) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
          rw [← levelW_indW_eq]; rfl
      _ = ∑ xj : ZMod n × ZMod p, indW X ((ZMod.chineseRemainder hcop).symm xj) :=
          (Fintype.sum_prod_type_right (fun xj : ZMod n × ZMod p => indW X ((ZMod.chineseRemainder hcop).symm xj))).symm
      _ = ∑ z : ZMod (n * p), indW X z :=
          Fintype.sum_equiv (ZMod.chineseRemainder hcop).symm.toEquiv _ _ (fun _ => rfl)
      _ = (X.card : ℤ) := sum_indW_card X
  exact Int.ofNat.inj (by simpa using h1)

lemma levelSet_card_const_of_vanishesAt_prime {n p : ℕ} [NeZero n] (hp : p.Prime)
    (hcop : Nat.Coprime n p) (X : Finset (ZMod (n * p)))
    (hvan : haveI : NeZero (n * p) := ⟨mul_ne_zero (NeZero.ne n) hp.ne_zero⟩
            VanishesAt (n * p) (indW X) p) :
    ∀ j₁ j₂ : ZMod p, (levelSet hcop X j₁).card = (levelSet hcop X j₂).card := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (n * p) := ⟨mul_ne_zero (NeZero.ne n) hp.ne_zero⟩
  have h1p : (1 : ℕ) * p = p := one_mul p
  have hdiff := (vanishesAt_mul_prime_iff hp hcop (one_dvd n) (indW X)).mp (h1p.symm ▸ hvan)
  intro j₁ j₂
  have h0 := hdiff j₁ j₂ 0 (by simp)
  have hcalc : ∑ x : ZMod n, ((levelW hcop (indW X) j₁ x - levelW hcop (indW X) j₂ x : ℤ) : ℂ) *
      chi n (0 * x) = (((levelSet hcop X j₁).card : ℤ) - ((levelSet hcop X j₂).card : ℤ) : ℂ) := by
    simp only [zero_mul, chi_zero, mul_one, Int.cast_sub, Finset.sum_sub_distrib,
      levelW_indW_eq]
    have hs1 : ∑ x : ZMod n, (indW (levelSet hcop X j₁) x : ℂ) = ((levelSet hcop X j₁).card : ℂ) := by
      have := sum_indW_card (levelSet hcop X j₁)
      exact_mod_cast this
    have hs2 : ∑ x : ZMod n, (indW (levelSet hcop X j₂) x : ℂ) = ((levelSet hcop X j₂).card : ℂ) := by
      have := sum_indW_card (levelSet hcop X j₂)
      exact_mod_cast this
    rw [hs1, hs2]
    simp
  rw [hcalc] at h0
  have hint : ((levelSet hcop X j₁).card : ℤ) - ((levelSet hcop X j₂).card : ℤ) = 0 :=
    Int.cast_eq_zero.mp (by exact_mod_cast h0)
  omega

lemma st_one : ST 1 := by
  intro A hA
  rcases (spectral_iff_exists_pair A).mp hA with ⟨_, hAne, _, _⟩
  have h0A : (0 : ZMod 1) ∈ A := by
    rcases hAne with ⟨a, ha⟩
    rwa [Subsingleton.elim a 0] at ha
  refine ⟨{0}, fun x => ?_⟩
  refine ⟨(⟨0, h0A⟩, ⟨0, Finset.mem_singleton_self 0⟩), Subsingleton.elim _ _, ?_⟩
  rintro ⟨⟨a, _⟩, ⟨b, _⟩⟩ _
  exact Prod.ext (Subtype.ext (Subsingleton.elim _ _)) (Subtype.ext (Subsingleton.elim _ _))

lemma st_step {n p : ℕ} [NeZero n] (hsq : Squarefree n) (hp : p.Prime)
    (hnp : n < p) (ih : ST n) : ST (n * p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (n * p) := ⟨mul_ne_zero (NeZero.ne n) hp.ne_zero⟩
  have hcop : Nat.Coprime n p :=
    (hp.coprime_iff_not_dvd.mpr fun hdvd =>
      not_le_of_gt hnp (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) hdvd)).symm
  let e := ZMod.chineseRemainder hcop
  intro A hA_spec
  rcases (spectral_iff_exists_pair A).mp hA_spec with ⟨S, hAS⟩
  have hSA : SpectralPair S A := spectralPair_symm hAS
  have hA_ne : A.Nonempty := hAS.1
  have hcard_eq : S.card = A.card := hAS.2.1
  -- Helper: if two distinct elements of Y agree in the first coordinate and SpectralPair X Y, then p ∣ X.card
  have hcol_dvd : ∀ (X Y : Finset (ZMod (n * p))), SpectralPair X Y →
      (∃ y₁ ∈ Y, ∃ y₂ ∈ Y, y₁ ≠ y₂ ∧ (e y₁).1 = (e y₂).1) →
      (∀ j₁ j₂ : ZMod p, (levelSet hcop X j₁).card = (levelSet hcop X j₂).card) ∧ p ∣ X.card := by
    intro X Y hXY ⟨y₁, hy₁, y₂, hy₂, hne, hfst⟩
    have hfst0 : (e (y₁ - y₂)).1 = 0 := by rw [map_sub, Prod.fst_sub, hfst, sub_self]
    have hsnd0 : (e (y₁ - y₂)).2 ≠ 0 := by
      intro h0
      have he0 : e (y₁ - y₂) = 0 := Prod.ext hfst0 h0
      exact hne (sub_eq_zero.mp (e.injective (he0.trans (map_zero e).symm)))
    have hord : addOrderOf (y₁ - y₂) = p := by
      rw [addOrderOf_crt hcop]
      change addOrderOf (e (y₁ - y₂)).1 * addOrderOf (e (y₁ - y₂)).2 = p
      rw [hfst0, addOrderOf_zero, one_mul]
      exact addOrderOf_prime_of_ne_zero hp hsnd0
    have hvan : VanishesAt (n * p) (indW X) p := by
      refine vanishesAt_of_exists hp.pos (indW X) ⟨y₁ - y₂, hord, ?_⟩
      rw [sum_indW_chi]
      exact hXY.2.2 y₁ hy₁ y₂ hy₂ hne
    have hconst := levelSet_card_const_of_vanishesAt_prime hp hcop X hvan
    refine ⟨hconst, ?_⟩
    have hsum : X.card = p * (levelSet hcop X 0).card := by
      rw [← sum_levelSet_card hcop X]
      have : ∑ j : ZMod p, (levelSet hcop X j).card = ∑ _j : ZMod p, (levelSet hcop X 0).card :=
        Finset.sum_congr rfl fun j _ => hconst j 0
      rw [this, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
    exact ⟨(levelSet hcop X 0).card, hsum⟩
  by_cases hpA : p ∣ A.card
  · -- CASE 2: p ∣ |A|
    rcases hpA with ⟨ℓ, hA_card⟩
    have hℓ_pos : 0 < ℓ := by
      have hpos : 0 < A.card := Finset.card_pos.mpr hA_ne
      rw [hA_card] at hpos
      exact Nat.pos_of_mul_pos_left hpos
    -- Pigeonhole on S and A since |S| = |A| = p * ℓ ≥ p > n
    have hlt_S : Fintype.card (ZMod n) < Fintype.card ↥S := by
      rw [ZMod.card, Fintype.card_coe, hcard_eq, hA_card]
      nlinarith
    obtain ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩, hne_s, heq_s⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun s : ↥S => (e s.1).1) hlt_S
    have hA_levels := (hcol_dvd A S hAS ⟨s₁, hs₁, s₂, hs₂, fun h => hne_s (Subtype.ext h), heq_s⟩).1
    have hA_lcard : ∀ j : ZMod p, (levelSet hcop A j).card = ℓ := by
      intro j
      have hsum : ∑ j' : ZMod p, (levelSet hcop A j').card = p * (levelSet hcop A j).card := by
        have : ∑ j' : ZMod p, (levelSet hcop A j').card = ∑ _j' : ZMod p, (levelSet hcop A j).card :=
          Finset.sum_congr rfl fun j' _ => hA_levels j' j
        rw [this, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
      rw [sum_levelSet_card] at hsum
      exact Nat.eq_of_mul_eq_mul_left hp.pos (hsum.symm.trans hA_card)
    have hlt_A : Fintype.card (ZMod n) < Fintype.card ↥A := by
      rw [ZMod.card, Fintype.card_coe, hA_card]
      nlinarith
    obtain ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩, hne_a, heq_a⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun a : ↥A => (e a.1).1) hlt_A
    have hS_levels := (hcol_dvd S A hSA ⟨a₁, ha₁, a₂, ha₂, fun h => hne_a (Subtype.ext h), heq_a⟩).1
    have hS_lcard : ∀ j : ZMod p, (levelSet hcop S j).card = ℓ := by
      intro j
      have hsum : ∑ j' : ZMod p, (levelSet hcop S j').card = p * (levelSet hcop S j).card := by
        have : ∑ j' : ZMod p, (levelSet hcop S j').card = ∑ _j' : ZMod p, (levelSet hcop S j).card :=
          Finset.sum_congr rfl fun j' _ => hS_levels j' j
        rw [this, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
      rw [sum_levelSet_card, hcard_eq] at hsum
      exact Nat.eq_of_mul_eq_mul_left hp.pos (hsum.symm.trans hA_card)
    -- Find a non-exceptional level j₀ of S
    have hj0_ex : ∃ j₀ : ZMod p, ∀ x ∈ levelSet hcop S j₀, ∃ s : ZMod p, s ≠ j₀ ∧ x ∈ levelSet hcop S s := by
      by_contra hall
      push Not at hall
      choose f hf_mem hf_uniq using hall
      have hf_inj : Function.Injective f := by
        intro j₁ j₂ heq
        by_contra hne
        exact hf_uniq j₁ j₂ (Ne.symm hne) (heq ▸ hf_mem j₂)
      have hle : Fintype.card (ZMod p) ≤ Fintype.card (ZMod n) := Fintype.card_le_of_injective f hf_inj
      rw [ZMod.card, ZMod.card] at hle
      omega
    rcases hj0_ex with ⟨j₀, hj₀⟩
    let E := levelSet hcop S j₀
    -- E is a common spectrum of every level A_j
    have hA_spec_j : ∀ j : ZMod p, Spectral (levelSet hcop A j) := by
      intro j
      rw [spectral_iff_exists_pair]
      refine ⟨E, Finset.card_pos.mp (by rw [hA_lcard]; exact hℓ_pos),
        by rw [hA_lcard, hS_lcard], ?_⟩
      intro u hu v hv huv
      let d := addOrderOf (u - v)
      have hd_dvd : d ∣ n := by
        have := addOrderOf_dvd_card (x := u - v); simpa [ZMod.card] using this
      have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 =>
        NeZero.ne n (by rw [h0, zero_dvd_iff] at hd_dvd; exact hd_dvd)
      have hu_S : e.symm (u, j₀) ∈ S := (Finset.mem_filter.mp hu).2
      have hv_S : e.symm (v, j₀) ∈ S := (Finset.mem_filter.mp hv).2
      have hne1 : e.symm (u, j₀) ≠ e.symm (v, j₀) := fun h =>
        huv (congr_arg Prod.fst (e.symm.injective h))
      have hord1 : addOrderOf (e.symm (u, j₀) - e.symm (v, j₀)) = d := by
        rw [addOrderOf_crt hcop]
        change addOrderOf (e (e.symm (u, j₀) - e.symm (v, j₀))).1 *
          addOrderOf (e (e.symm (u, j₀) - e.symm (v, j₀))).2 = d
        rw [map_sub, e.apply_symm_apply, e.apply_symm_apply]
        simp [d]
      have hvan_d : VanishesAt (n * p) (indW A) d := by
        refine vanishesAt_of_exists hd_pos (indW A) ⟨_, hord1, ?_⟩
        rw [sum_indW_chi]
        exact hAS.2.2 _ hu_S _ hv_S hne1
      obtain ⟨s, hs_ne, hu_s⟩ := hj₀ u hu
      have hus_S : e.symm (u, s) ∈ S := (Finset.mem_filter.mp hu_s).2
      have hne2 : e.symm (u, s) ≠ e.symm (v, j₀) := fun h =>
        huv (congr_arg Prod.fst (e.symm.injective h))
      have hord2 : addOrderOf (e.symm (u, s) - e.symm (v, j₀)) = d * p := by
        rw [addOrderOf_crt hcop]
        change addOrderOf (e (e.symm (u, s) - e.symm (v, j₀))).1 *
          addOrderOf (e (e.symm (u, s) - e.symm (v, j₀))).2 = d * p
        rw [map_sub, e.apply_symm_apply, e.apply_symm_apply]
        simp only [Prod.fst_sub, Prod.snd_sub]
        rw [addOrderOf_prime_of_ne_zero hp (sub_ne_zero.mpr hs_ne)]
      have hvan_dp : VanishesAt (n * p) (indW A) (d * p) := by
        refine vanishesAt_of_exists (mul_pos hd_pos hp.pos) (indW A) ⟨_, hord2, ?_⟩
        rw [sum_indW_chi]
        exact hAS.2.2 _ hus_S _ hv_S hne2
      have hlev := levelwise_vanishesAt hp hcop hd_dvd (indW A) hvan_dp hvan_d j (u - v) rfl
      have heq_sum : ∑ x : ZMod n, (levelW hcop (indW A) j x : ℂ) * chi n ((u - v) * x) =
          ∑ a ∈ levelSet hcop A j, chi n ((u - v) * a) := by
        simp_rw [levelW_indW_eq]
        exact sum_indW_chi (levelSet hcop A j) (u - v)
      rwa [heq_sum] at hlev
    -- By IH and canonical square-free subgroup complement, every A_j tiles ZMod n with subgpFinset n ℓ
    have htile_j : ∀ j : ZMod p, TilesWith (levelSet hcop A j) (subgpFinset n ℓ) := by
      intro j
      rcases ih (levelSet hcop A j) (hA_spec_j j) with ⟨B_j, hB_j⟩
      have hsub := tilesWith_subgroup_of_squarefree hsq hB_j
      rwa [hA_lcard j] at hsub
    -- Lift to ZMod (n * p) using D = e.symm (subgpFinset n ℓ × {0})
    let D : Finset (ZMod (n * p)) := (subgpFinset n ℓ).image fun c => e.symm (c, 0)
    refine ⟨D, fun z => ?_⟩
    let u := (e z).1
    let j := (e z).2
    rcases htile_j j u with ⟨⟨⟨a₀, ha₀⟩, ⟨c₀, hc₀⟩⟩, hsum_u, huniq_u⟩
    have ha_A : e.symm (a₀, j) ∈ A := (Finset.mem_filter.mp ha₀).2
    have hc_D : e.symm (c₀, 0) ∈ D := Finset.mem_image.mpr ⟨c₀, hc₀, rfl⟩
    refine ⟨(⟨e.symm (a₀, j), ha_A⟩, ⟨e.symm (c₀, 0), hc_D⟩), ?_, ?_⟩
    · apply e.injective
      rw [map_add, e.apply_symm_apply, e.apply_symm_apply]
      apply Prod.ext
      · simpa [u] using hsum_u
      · simp [j]
    · rintro ⟨⟨a, ha⟩, ⟨d', hd'⟩⟩ hsum_z
      rcases Finset.mem_image.mp hd' with ⟨c, hc, rfl⟩
      have hez := congr_arg e hsum_z
      rw [map_add, e.apply_symm_apply] at hez
      have hj_eq : (e a).2 = j := by
        have := congr_arg Prod.snd hez
        simpa [j] using this
      have ha_eq : a = e.symm ((e a).1, j) := by
        apply e.injective
        rw [e.apply_symm_apply]
        exact Prod.ext rfl hj_eq
      have ha_lev : (e a).1 ∈ levelSet hcop A j := by
        rw [levelSet, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, ha_eq ▸ ha⟩
      have hfst_sum : (e a).1 + c = u := by
        have := congr_arg Prod.fst hez
        simpa [u] using this
      have hpair := huniq_u (⟨(e a).1, ha_lev⟩, ⟨c, hc⟩) hfst_sum
      have ha1 : (e a).1 = a₀ := congr_arg (fun p => p.1.1) hpair
      have hc1 : c = c₀ := congr_arg (fun p => p.2.1) hpair
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · dsimp only; rw [ha_eq, ha1]
      · dsimp only; rw [hc1]
  · -- CASE 1: ¬ p ∣ |A|
    have hinj_A : Set.InjOn (fun a : ZMod (n * p) => (e a).1) A := by
      intro a₁ ha₁ a₂ ha₂ heq
      by_contra hne
      have hdvd := (hcol_dvd S A hSA ⟨a₁, ha₁, a₂, ha₂, hne, heq⟩).2
      rw [hcard_eq] at hdvd
      exact hpA hdvd
    have hinj_S : Set.InjOn (fun s : ZMod (n * p) => (e s).1) S := by
      intro s₁ hs₁ s₂ hs₂ heq
      by_contra hne
      exact hpA (hcol_dvd A S hAS ⟨s₁, hs₁, s₂, hs₂, hne, heq⟩).2
    let B : Finset (ZMod n) := A.image fun a => (e a).1
    let S' : Finset (ZMod n) := S.image fun s => (e s).1
    have hB_card : B.card = A.card := Finset.card_image_of_injOn hinj_A
    have hS'_card : S'.card = S.card := Finset.card_image_of_injOn hinj_S
    have hA_lt_p : A.card < p := by
      have hle : B.card ≤ n := by
        calc B.card ≤ (Finset.univ : Finset (ZMod n)).card := Finset.card_le_univ B
          _ = n := ZMod.card n
      omega
    -- Show projW hcop (indW A) = indW B
    have hproj_eq : ∀ b : ZMod n, projW hcop (indW A) b = indW B b := by
      intro b
      simp only [projW, levelW, indW]
      by_cases hb : b ∈ B
      · rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
        have huniq_j : ∀ j : ZMod p, (ZMod.chineseRemainder hcop).symm ((e a).1, j) ∈ A ↔ j = (e a).2 := by
          intro j
          constructor
          · intro hmem
            have heq_a : e.symm ((e a).1, j) = a :=
              hinj_A hmem ha (by dsimp only; rw [e.apply_symm_apply])
            have := congr_arg (fun z => (e z).2) heq_a
            simpa [e.apply_symm_apply] using this
          · rintro rfl
            have : e.symm ((e a).1, (e a).2) = a := by
              rw [Prod.mk.eta, e.symm_apply_apply]
            rwa [this]
        simp_rw [huniq_j]
        simp [hb]
      · have hnone : ∀ j : ZMod p, (ZMod.chineseRemainder hcop).symm (b, j) ∉ A := by
          intro j hmem
          apply hb
          exact Finset.mem_image.mpr ⟨e.symm (b, j), hmem, by rw [e.apply_symm_apply]⟩
        simp [hb, hnone]
    -- Prove Spectral B with spectrum S'
    have hB_spec : Spectral B := by
      rw [spectral_iff_exists_pair]
      refine ⟨S', hA_ne.image _, by rw [hS'_card, hB_card, hcard_eq], ?_⟩
      intro x' hx' y' hy' hxy'
      rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
      have hxy : x ≠ y := fun h => hxy' (by rw [h])
      let d := addOrderOf ((e x).1 - (e y).1)
      have hd_dvd : d ∣ n := by
        have := addOrderOf_dvd_card (x := (e x).1 - (e y).1); simpa [ZMod.card] using this
      have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 =>
        NeZero.ne n (by rw [h0, zero_dvd_iff] at hd_dvd; exact hd_dvd)
      have hsum_xy : ∑ z : ZMod (n * p), (indW A z : ℂ) * chi (n * p) ((x - y) * z) = 0 := by
        rw [sum_indW_chi]
        exact hAS.2.2 x hx y hy hxy
      have hord_xy : addOrderOf (x - y) = d * addOrderOf (e (x - y)).2 := by
        rw [addOrderOf_crt hcop]
        change addOrderOf (e (x - y)).1 * addOrderOf (e (x - y)).2 = _
        rw [map_sub, Prod.fst_sub]
      have hord2_dvd : addOrderOf (e (x - y)).2 ∣ p := by
        have := addOrderOf_dvd_card (x := (e (x - y)).2); simpa [ZMod.card] using this
      have hvan_d : VanishesAt (n * p) (indW A) d := by
        rcases hp.eq_one_or_self_of_dvd _ hord2_dvd with h1 | hp2
        · rw [h1, mul_one] at hord_xy
          exact vanishesAt_of_exists hd_pos (indW A) ⟨x - y, hord_xy, hsum_xy⟩
        · rw [hp2] at hord_xy
          have hvan_dp : VanishesAt (n * p) (indW A) (d * p) :=
            vanishesAt_of_exists (mul_pos hd_pos hp.pos) (indW A) ⟨x - y, hord_xy, hsum_xy⟩
          by_contra hnd
          have hbound := laba_marshall_bound hsq hp hcop hd_dvd (indW A)
            (fun z => by simp only [indW]; split_ifs <;> norm_num) hvan_dp hnd
          rw [sum_indW_card] at hbound
          omega
      have hproj_van := (vanishesAt_proj_iff hp hcop hd_dvd (indW A)).mp hvan_d ((e x).1 - (e y).1) rfl
      have hrew : ∑ b : ZMod n, (projW hcop (indW A) b : ℂ) * chi n (((e x).1 - (e y).1) * b) =
          ∑ b ∈ B, chi n (((e x).1 - (e y).1) * b) := by
        simp_rw [hproj_eq]
        exact sum_indW_chi B ((e x).1 - (e y).1)
      rwa [hrew] at hproj_van
    -- Lift tiling B ⊕ C = ZMod n to A ⊕ e.symm (C × ZMod p) = ZMod (n * p)
    rcases ih B hB_spec with ⟨C, hBC⟩
    let D : Finset (ZMod (n * p)) := (C ×ˢ (Finset.univ : Finset (ZMod p))).image e.symm
    refine ⟨D, fun z => ?_⟩
    rcases hBC (e z).1 with ⟨⟨⟨b₀, hb₀⟩, ⟨c₀, hc₀⟩⟩, hsum_u, huniq_u⟩
    rcases Finset.mem_image.mp hb₀ with ⟨a₀, ha₀, ha₀_fst⟩
    let j₀ : ZMod p := (e z).2 - (e a₀).2
    have hd₀_D : e.symm (c₀, j₀) ∈ D :=
      Finset.mem_image.mpr ⟨(c₀, j₀), Finset.mem_product.mpr ⟨hc₀, Finset.mem_univ _⟩, rfl⟩
    refine ⟨(⟨a₀, ha₀⟩, ⟨e.symm (c₀, j₀), hd₀_D⟩), ?_, ?_⟩
    · apply e.injective
      rw [map_add, e.apply_symm_apply]
      apply Prod.ext
      · simpa [ha₀_fst] using hsum_u
      · simp [j₀]
    · rintro ⟨⟨a, ha⟩, ⟨d', hd'⟩⟩ hsum_z
      rcases Finset.mem_image.mp hd' with ⟨⟨c, j⟩, hcj, rfl⟩
      have hc : c ∈ C := (Finset.mem_product.mp hcj).1
      have hez := congr_arg e hsum_z
      rw [map_add, e.apply_symm_apply] at hez
      have ha_B : (e a).1 ∈ B := Finset.mem_image.mpr ⟨a, ha, rfl⟩
      have hfst_sum : (e a).1 + c = (e z).1 := by
        have := congr_arg Prod.fst hez
        simpa using this
      have hpair := huniq_u (⟨(e a).1, ha_B⟩, ⟨c, hc⟩) hfst_sum
      have ha_fst : (e a).1 = b₀ := congr_arg (fun p => p.1.1) hpair
      have hc_eq : c = c₀ := congr_arg (fun p => p.2.1) hpair
      have ha_eq : a = a₀ := hinj_A ha ha₀ (ha_fst.trans ha₀_fst.symm)
      have hj_eq : j = j₀ := by
        have hsnd := congr_arg Prod.snd hez
        simp only [Prod.snd_add, ha_eq] at hsnd
        exact eq_sub_of_add_eq' hsnd
      refine Prod.ext (Subtype.ext ha_eq) (Subtype.ext ?_)
      dsimp only
      rw [hc_eq, hj_eq]

lemma squarefree_mul_of_coprime {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (hcop : Nat.Coprime a b) : Squarefree (a * b) := by
  rw [Nat.squarefree_mul_iff]
  exact ⟨hcop, ha, hb⟩

lemma st_of_growing_primes : ∀ (k : ℕ) (p : Fin k → ℕ),
    (∀ i, (p i).Prime) →
    (∀ i : Fin k, 0 < i.val →
      (∏ j ∈ Finset.univ.filter (fun j : Fin k => j < i), p j) < p i) →
    (∏ i, p i) ≠ 0 ∧ Squarefree (∏ i, p i) ∧ ST (∏ i, p i) := by
  intro k
  induction k with
  | zero =>
    intro p _ _
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact ⟨one_ne_zero, squarefree_one, st_one⟩
  | succ k ih =>
    intro p hprime hgrow
    let p' : Fin k → ℕ := fun j => p j.castSucc
    have hprime' : ∀ j : Fin k, (p' j).Prime := fun j => hprime j.castSucc
    have hgrow' : ∀ i : Fin k, 0 < i.val →
        (∏ j ∈ Finset.univ.filter (fun j : Fin k => j < i), p' j) < p' i := by
      intro i hi
      have hgi := hgrow i.castSucc hi
      have hprod_eq :
          (∏ j ∈ Finset.univ.filter (fun j : Fin k => j < i), p' j) =
          (∏ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => j < i.castSucc), p j) := by
        refine Finset.prod_bij (fun j _ => j.castSucc) ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_filter] at hj ⊢
          exact ⟨Finset.mem_univ _, Fin.castSucc_lt_castSucc_iff.mpr hj.2⟩
        · intro j₁ _ j₂ _ h
          exact Fin.castSucc_injective k h
        · intro j hj
          rw [Finset.mem_filter] at hj
          have hlt : j.val < k := lt_trans hj.2 i.isLt
          refine ⟨⟨j.val, hlt⟩, ?_, Fin.ext rfl⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hj.2⟩
        · intro j _
          rfl
      rw [hprod_eq]
      exact hgi
    obtain ⟨hn_ne, hn_sq, hn_st⟩ := ih p' hprime' hgrow'
    let n := ∏ j : Fin k, p' j
    let q := p (Fin.last k)
    have hq_prime : q.Prime := hprime (Fin.last k)
    have hprod_split : (∏ i : Fin (k + 1), p i) = n * q := Fin.prod_univ_castSucc p
    have hnq : n < q := by
      cases k with
      | zero =>
        have hn1 : n = 1 := by simp [n]
        rw [hn1]
        exact hq_prime.one_lt
      | succ m =>
        have hgl := hgrow (Fin.last (m + 1)) (Nat.succ_pos m)
        have hfilt_eq :
            (∏ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => j < Fin.last (m + 1)), p j) = n := by
          symm
          refine Finset.prod_bij (fun j _ => j.castSucc) ?_ ?_ ?_ ?_
          · intro j _
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, Fin.castSucc_lt_last j⟩
          · intro j₁ _ j₂ _ h
            exact Fin.castSucc_injective (m + 1) h
          · intro j hj
            rw [Finset.mem_filter] at hj
            exact ⟨⟨j.val, hj.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro j _
            rfl
        rwa [hfilt_eq] at hgl
    have : NeZero n := ⟨hn_ne⟩
    have hcop : Nat.Coprime n q :=
      (hq_prime.coprime_iff_not_dvd.mpr fun hdvd =>
        not_le_of_gt hnq (Nat.le_of_dvd (Nat.pos_of_ne_zero hn_ne) hdvd)).symm
    rw [hprod_split]
    refine ⟨mul_ne_zero hn_ne hq_prime.ne_zero,
      squarefree_mul_of_coprime hn_sq hq_prime.squarefree hcop,
      st_step hn_sq hq_prime hnq hn_st⟩

lemma main_proof :
    ∀ (k : ℕ) (p : Fin k → ℕ),
      0 < k → Function.Injective p → (∀ i, (p i).Prime) →
      (∀ i : Fin k, 0 < i.val →
        (∏ j ∈ Finset.univ.filter (fun j : Fin k => j < i), p j) < p i) →
      ∀ A : Finset (ZMod (∏ i, p i)), Spectral A ↔ Tiles A := by
  intro k p _ _ hprime hgrow A
  obtain ⟨hne, hsq, hst⟩ := st_of_growing_primes k p hprime hgrow
  have : NeZero (∏ i, p i) := ⟨hne⟩
  exact ⟨hst A, tiles_imp_spectral_of_squarefree hsq⟩

end OMAProof_arxiv_2607_26534

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_26534.main :=
  OMAProof_arxiv_2607_26534.main_proof
