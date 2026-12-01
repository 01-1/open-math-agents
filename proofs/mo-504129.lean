import OMAStatements.S_mo_504129
import Mathlib

namespace OMA.P_mo_504129

open MvPolynomial OMA.S_mo_504129

variable {k : Type} [Field k]

/-! ## P1: projections onto the two components and their intersection line -/

noncomputable def piA : MvPolynomial (Fin 5) k →ₐ[k] MvPolynomial (Fin 5) k :=
  aeval ![X 0, X 1, X 2, 0, 0]

noncomputable def piB : MvPolynomial (Fin 5) k →ₐ[k] MvPolynomial (Fin 5) k :=
  aeval ![0, 0, X 2, X 3, X 4]

noncomputable def piC : MvPolynomial (Fin 5) k →ₐ[k] MvPolynomial (Fin 5) k :=
  aeval ![0, 0, X 2, 0, 0]

/-- lift of formImage -/
noncomputable def F (c : Fin 3 → k) : MvPolynomial (Fin 5) k :=
  C (c 0) * (X 0 - X 3) + C (c 1) * (X 1 - X 4) + C (c 2) * X 2

lemma formImage_eq (c : Fin 3 → k) : formImage c = Ideal.Quotient.mk (srIdeal k) (F c) := rfl

private lemma comp_eq (f g h : MvPolynomial (Fin 5) k →ₐ[k] MvPolynomial (Fin 5) k)
    (H : f.comp g = h) (p : MvPolynomial (Fin 5) k) : f (g p) = h p := by
  rw [← H]; rfl

lemma piA_piA (p : MvPolynomial (Fin 5) k) : piA (piA p) = piA p :=
  comp_eq _ _ _ (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [piA]) p
lemma piA_piB (p : MvPolynomial (Fin 5) k) : piA (piB p) = piC p :=
  comp_eq _ _ _ (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [piA, piB, piC]) p
lemma piB_piA (p : MvPolynomial (Fin 5) k) : piB (piA p) = piC p :=
  comp_eq _ _ _ (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [piA, piB, piC]) p
lemma piB_piB (p : MvPolynomial (Fin 5) k) : piB (piB p) = piB p :=
  comp_eq _ _ _ (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [piB]) p
lemma piC_piA (p : MvPolynomial (Fin 5) k) : piC (piA p) = piC p :=
  comp_eq _ _ _ (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [piA, piC]) p
lemma piC_piB (p : MvPolynomial (Fin 5) k) : piC (piB p) = piC p :=
  comp_eq _ _ _ (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [piB, piC]) p
lemma piA_piC (p : MvPolynomial (Fin 5) k) : piA (piC p) = piC p :=
  comp_eq _ _ _ (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [piA, piC]) p
lemma piB_piC (p : MvPolynomial (Fin 5) k) : piB (piC p) = piC p :=
  comp_eq _ _ _ (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [piB, piC]) p

lemma piA_F (c : Fin 3 → k) : piA (F c) = C (c 0) * X 0 + C (c 1) * X 1 + C (c 2) * X 2 := by
  simp [F, piA, MvPolynomial.algebraMap_eq]
lemma piB_F (c : Fin 3 → k) :
    piB (F c) = C (-c 0) * X 3 + C (-c 1) * X 4 + C (c 2) * X 2 := by
  simp [F, piB, MvPolynomial.algebraMap_eq]
lemma piC_F (c : Fin 3 → k) : piC (F c) = C (c 2) * X 2 := by
  simp [F, piC, MvPolynomial.algebraMap_eq]

private lemma coeff_proj (φ : MvPolynomial (Fin 5) k →ₐ[k] MvPolynomial (Fin 5) k)
    (S : Fin 5 → Prop) (hφ : ∀ i, (S i → φ (X i) = X i) ∧ (¬ S i → φ (X i) = 0))
    (p : MvPolynomial (Fin 5) k) :
    ∀ m : Fin 5 →₀ ℕ, (∀ i, ¬ S i → m i = 0) → coeff m (φ p) = coeff m p := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => intro m _; rw [MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq]
  | add p q hp hq => intro m hm; rw [map_add, coeff_add, coeff_add, hp m hm, hq m hm]
  | mul_X p i ih =>
    intro m hm
    rw [map_mul]
    by_cases hi : S i
    · rw [(hφ i).1 hi, coeff_mul_X', coeff_mul_X']
      split_ifs
      · exact ih _ (fun j hj => by simp [hm j hj])
      · rfl
    · rw [(hφ i).2 hi, mul_zero, coeff_zero, coeff_mul_X', if_neg]
      simp [hm i hi]

private lemma coeff_piA (p : MvPolynomial (Fin 5) k) (m : Fin 5 →₀ ℕ) (h3 : m 3 = 0)
    (h4 : m 4 = 0) : coeff m (piA p) = coeff m p :=
  coeff_proj piA (fun i => i.val < 3) (by intro i; fin_cases i <;> simp [piA]) p m
    (by intro i hi; fin_cases i <;> simp_all)

private lemma coeff_piB (p : MvPolynomial (Fin 5) k) (m : Fin 5 →₀ ℕ) (h0 : m 0 = 0)
    (h1 : m 1 = 0) : coeff m (piB p) = coeff m p :=
  coeff_proj piB (fun i => 2 ≤ i.val) (by intro i; fin_cases i <;> simp [piB]) p m
    (by intro i hi; fin_cases i <;> simp_all)

private lemma srIdeal_eq : srIdeal k = Ideal.span ((fun s => monomial s (1 : k)) ''
    {Finsupp.single 0 1 + Finsupp.single 3 1, Finsupp.single 0 1 + Finsupp.single 4 1,
     Finsupp.single 1 1 + Finsupp.single 3 1, Finsupp.single 1 1 + Finsupp.single 4 1}) := by
  simp only [srIdeal, Set.image_insert_eq, Set.image_singleton, X, monomial_mul, mul_one]

lemma mem_srIdeal_iff (p : MvPolynomial (Fin 5) k) :
    p ∈ srIdeal k ↔ piA p = 0 ∧ piB p = 0 := by
  constructor
  · intro hp
    have hA : srIdeal k ≤ RingHom.ker (piA (k := k)).toRingHom := by
      rw [srIdeal, Ideal.span_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [piA]
    have hB : srIdeal k ≤ RingHom.ker (piB (k := k)).toRingHom := by
      rw [srIdeal, Ideal.span_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [piB]
    exact ⟨hA hp, hB hp⟩
  · rintro ⟨hA, hB⟩
    rw [srIdeal_eq, mem_ideal_span_monomial_image]
    intro xi hxi
    rw [mem_support_iff] at hxi
    have h34 : xi 3 ≠ 0 ∨ xi 4 ≠ 0 := by
      by_contra h
      push Not at h
      apply hxi
      rw [← coeff_piA p xi h.1 h.2, hA, coeff_zero]
    have h01 : xi 0 ≠ 0 ∨ xi 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hxi
      rw [← coeff_piB p xi h.1 h.2, hB, coeff_zero]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
    rcases h01 with h01 | h01 <;> rcases h34 with h34 | h34
    · left; intro i; fin_cases i <;> simp <;> omega
    · right; left; intro i; fin_cases i <;> simp <;> omega
    · right; right; left; intro i; fin_cases i <;> simp <;> omega
    · right; right; right; intro i; fin_cases i <;> simp <;> omega

/-! ## P2: divisibility among linear forms -/

lemma lin_eval (a b c : k) (i j l : Fin 5) (x : Fin 5 → k) :
    eval x (C a * X i + C b * X j + C c * X l) = a * x i + b * x j + c * x l := by
  simp

lemma lin_eval_i {a b c : k} {i j l : Fin 5} (hij : i ≠ j) (hil : i ≠ l) :
    eval (Pi.single i 1) (C a * X i + C b * X j + C c * X l) = a := by
  rw [lin_eval, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, Pi.single_eq_of_ne hil.symm]
  ring

lemma lin_eval_j {a b c : k} {i j l : Fin 5} (hij : i ≠ j) (hjl : j ≠ l) :
    eval (Pi.single j 1) (C a * X i + C b * X j + C c * X l) = b := by
  rw [lin_eval, Pi.single_eq_same, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hjl.symm]
  ring

lemma lin_eval_l {a b c : k} {i j l : Fin 5} (hil : i ≠ l) (hjl : j ≠ l) :
    eval (Pi.single l 1) (C a * X i + C b * X j + C c * X l) = c := by
  rw [lin_eval, Pi.single_eq_same, Pi.single_eq_of_ne hil, Pi.single_eq_of_ne hjl]
  ring

lemma lin_ne_zero {a b c : k} {i j l : Fin 5} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (h0 : ¬(a = 0 ∧ b = 0 ∧ c = 0)) :
    C a * X i + C b * X j + C c * X l ≠ (0 : MvPolynomial (Fin 5) k) := by
  intro h
  apply h0
  refine ⟨?_, ?_, ?_⟩
  · have e := lin_eval_i (a := a) (b := b) (c := c) (j := j) (l := l) hij hil
    rw [h, map_zero] at e; exact e.symm
  · have e := lin_eval_j (a := a) (b := b) (c := c) (i := i) (l := l) hij hjl
    rw [h, map_zero] at e; exact e.symm
  · have e := lin_eval_l (a := a) (b := b) (c := c) (i := i) (j := j) hil hjl
    rw [h, map_zero] at e; exact e.symm

lemma lin_totalDegree_le (a b c : k) (i j l : Fin 5) :
    (C a * X i + C b * X j + C c * X l : MvPolynomial (Fin 5) k).totalDegree ≤ 1 := by
  have h1 : ∀ (r : k) (m : Fin 5), (C r * X m : MvPolynomial (Fin 5) k).totalDegree ≤ 1 := by
    intro r m
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    rw [totalDegree_X]
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
    (max_le (h1 a i) (h1 b j))) (h1 c l))

lemma lin_ne_C {a b c : k} {i j l : Fin 5} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (h0 : ¬(a = 0 ∧ b = 0 ∧ c = 0)) (r : k) :
    C a * X i + C b * X j + C c * X l ≠ (C r : MvPolynomial (Fin 5) k) := by
  intro h
  have h2 := congrArg (eval (0 : Fin 5 → k)) h
  rw [lin_eval, eval_C] at h2
  simp only [Pi.zero_apply, mul_zero, add_zero] at h2
  apply lin_ne_zero hij hil hjl h0
  rw [h, ← h2, map_zero]

lemma lin_totalDegree_pos {a b c : k} {i j l : Fin 5} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (h0 : ¬(a = 0 ∧ b = 0 ∧ c = 0)) :
    (C a * X i + C b * X j + C c * X l : MvPolynomial (Fin 5) k).totalDegree ≠ 0 := by
  intro h
  rw [totalDegree_eq_zero_iff_eq_C] at h
  exact lin_ne_C hij hil hjl h0 _ h

lemma lin_irreducible {a b c : k} {i j l : Fin 5} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (h0 : ¬(a = 0 ∧ b = 0 ∧ c = 0)) :
    Irreducible (C a * X i + C b * X j + C c * X l : MvPolynomial (Fin 5) k) := by
  have hne := lin_ne_zero hij hil hjl h0
  have hpos := lin_totalDegree_pos hij hil hjl h0
  have hle := lin_totalDegree_le a b c i j l
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu⟩
    have h1 : (C a * X i + C b * X j + C c * X l : MvPolynomial (Fin 5) k) *
        (u⁻¹ : (MvPolynomial (Fin 5) k)ˣ) = 1 := by rw [← hu]; simp
    have hu0 : ((u⁻¹ : (MvPolynomial (Fin 5) k)ˣ) : MvPolynomial (Fin 5) k) ≠ 0 :=
      Units.ne_zero _
    have h2 := totalDegree_mul_of_isDomain hne hu0
    rw [h1, totalDegree_one] at h2
    omega
  · intro p q hpq
    have hp : p ≠ 0 := by rintro rfl; rw [zero_mul] at hpq; exact hne hpq
    have hq : q ≠ 0 := by rintro rfl; rw [mul_zero] at hpq; exact hne hpq
    have h2 := totalDegree_mul_of_isDomain hp hq
    rw [← hpq] at h2
    have unit_of : ∀ s : MvPolynomial (Fin 5) k, s ≠ 0 → s.totalDegree = 0 → IsUnit s := by
      intro s hs hs0
      rw [totalDegree_eq_zero_iff_eq_C] at hs0
      rw [hs0] at hs ⊢
      refine (Ne.isUnit ?_).map C
      intro hc; apply hs; rw [hc, map_zero]
    by_cases hp0 : p.totalDegree = 0
    · exact Or.inl (unit_of p hp hp0)
    · exact Or.inr (unit_of q hq (by omega))

lemma lin_dvd {a b c a' b' c' : k} {i j l : Fin 5} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (h0 : ¬(a = 0 ∧ b = 0 ∧ c = 0))
    (hind : ∀ κ : k, ¬(a' = κ * a ∧ b' = κ * b ∧ c' = κ * c))
    {y : MvPolynomial (Fin 5) k}
    (h : (C a * X i + C b * X j + C c * X l) ∣ (C a' * X i + C b' * X j + C c' * X l) * y) :
    (C a * X i + C b * X j + C c * X l) ∣ y := by
  have hprime := (lin_irreducible hij hil hjl h0).prime
  rcases hprime.dvd_or_dvd h with ⟨q, hq⟩ | hy
  · exfalso
    obtain ⟨κ, hκ⟩ : ∃ κ : k, q = C κ := by
      by_cases hq0 : q = 0
      · exact ⟨0, by rw [hq0, map_zero]⟩
      · have hne := lin_ne_zero hij hil hjl h0
        have hpos := lin_totalDegree_pos hij hil hjl h0
        have hle := lin_totalDegree_le a' b' c' i j l
        have h2 := totalDegree_mul_of_isDomain hne hq0
        rw [← hq] at h2
        exact ⟨_, (totalDegree_eq_zero_iff_eq_C).mp (by omega)⟩
    rw [hκ] at hq
    apply hind κ
    refine ⟨?_, ?_, ?_⟩
    · have := congrArg (eval (Pi.single i 1)) hq
      rw [map_mul, lin_eval_i hij hil, lin_eval_i hij hil, eval_C] at this
      rw [this, mul_comm]
    · have := congrArg (eval (Pi.single j 1)) hq
      rw [map_mul, lin_eval_j hij hjl, lin_eval_j hij hjl, eval_C] at this
      rw [this, mul_comm]
    · have := congrArg (eval (Pi.single l 1)) hq
      rw [map_mul, lin_eval_l hil hjl, lin_eval_l hil hjl, eval_C] at this
      rw [this, mul_comm]
  · exact hy

/-! ## P3: linear algebra -/

lemma card_le {m : ℕ} {v : Fin m → Fin 3 → k} (hv : LinearIndependent k v) : m ≤ 3 := by
  have h := hv.fintype_card_le_finrank
  simpa [Module.finrank_fin_fun] using h

lemma indep1 {v : Fin 1 → Fin 3 → k} (hv : LinearIndependent k v) : v 0 ≠ 0 := hv.ne_zero 0

lemma indep2 {v : Fin 2 → Fin 3 → k} (hv : LinearIndependent k v) :
    v 0 ≠ 0 ∧ ∀ κ : k, v 1 ≠ κ • v 0 := by
  refine ⟨hv.ne_zero 0, fun κ hκ => ?_⟩
  have h := Fintype.linearIndependent_iff.1 hv ![κ, -1] (by
    simp [Fin.sum_univ_two, hκ])
  have := h 1
  simp at this

/-- the first two vectors of an independent triple are independent -/
lemma indep3_12 {v : Fin 3 → Fin 3 → k} (hv : LinearIndependent k v) :
    v 0 ≠ 0 ∧ ∀ κ : k, v 1 ≠ κ • v 0 := by
  refine ⟨hv.ne_zero 0, fun κ hκ => ?_⟩
  have h := Fintype.linearIndependent_iff.1 hv ![κ, -1, 0] (by
    simp [Fin.sum_univ_three, hκ])
  have := h 1
  simp at this

lemma ell_ne {c d : Fin 3 → k} (hc : c ≠ 0) (hind : ∀ κ : k, d ≠ κ • c)
    (h2 : c 2 ≠ 0 ∨ d 2 ≠ 0) :
    ¬(d 2 * c 0 - c 2 * d 0 = 0 ∧ d 2 * c 1 - c 2 * d 1 = 0) := by
  rintro ⟨h0, h1⟩
  by_cases hc2 : c 2 = 0
  · have hd2 : d 2 ≠ 0 := h2.resolve_left (not_not.2 hc2)
    rw [hc2] at h0 h1
    have e0 : c 0 = 0 := by
      have : d 2 * c 0 = 0 := by linear_combination h0
      exact (mul_eq_zero.1 this).resolve_left hd2
    have e1 : c 1 = 0 := by
      have : d 2 * c 1 = 0 := by linear_combination h1
      exact (mul_eq_zero.1 this).resolve_left hd2
    apply hc
    funext i
    fin_cases i <;> simp [e0, e1, hc2]
  · apply hind (d 2 / c 2)
    funext i
    fin_cases i
    · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination -h0
    · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination -h1
    · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul]
      field_simp

lemma locus1 {v : Fin 1 → Fin 3 → k} (hv : LinearIndependent k v) : ¬LocusInE3Line v := by
  unfold LocusInE3Line
  push_neg
  by_cases h : v 0 0 = 0 ∧ v 0 1 = 0
  · refine ⟨![1, 0, 0], ?_, ?_⟩
    · intro i
      fin_cases i
      simp [Fin.sum_univ_three, h.1]
    · simp
  · refine ⟨![v 0 1, -v 0 0, 0], ?_, ?_⟩
    · intro i
      fin_cases i
      simp [Fin.sum_univ_three]
      ring
    · intro h0
      simp at h0 ⊢
      exact fun h1 => h ⟨h1, h0⟩

lemma locus2 {v : Fin 2 → Fin 3 → k} (hv : LinearIndependent k v) :
    LocusInE3Line v ↔ (v 0 2 = 0 ∧ v 1 2 = 0) := by
  obtain ⟨hv0, hind⟩ := indep2 hv
  constructor
  · intro hL
    by_contra hn
    have h2 : v 0 2 ≠ 0 ∨ v 1 2 ≠ 0 := by tauto
    have hp := hL ![v 0 1 * v 1 2 - v 0 2 * v 1 1, v 0 2 * v 1 0 - v 0 0 * v 1 2,
      v 0 0 * v 1 1 - v 0 1 * v 1 0] (by
        intro i
        fin_cases i <;> simp [Fin.sum_univ_three] <;> ring)
    simp at hp
    apply ell_ne hv0 hind h2
    constructor
    · linear_combination -hp.2
    · linear_combination hp.1
  · rintro ⟨ha, hb⟩ p hp
    have e0 := hp 0
    have e1 := hp 1
    simp [Fin.sum_univ_three, ha, hb] at e0 e1
    have hdet : v 0 0 * v 1 1 - v 0 1 * v 1 0 ≠ 0 := by
      intro hdet
      by_cases hA : v 0 0 = 0
      · have hB : v 0 1 ≠ 0 := by
          intro hB
          apply hv0
          funext i
          fin_cases i <;> simp [hA, hB, ha]
        apply hind (v 1 1 / v 0 1)
        funext i
        fin_cases i
        · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul]
          field_simp
          linear_combination -hdet
        · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul]
          field_simp
        · simp [ha, hb]
      · apply hind (v 1 0 / v 0 0)
        funext i
        fin_cases i
        · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul]
          field_simp
        · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul]
          field_simp
          linear_combination hdet
        · simp [ha, hb]
    constructor
    · have : p 0 * (v 0 0 * v 1 1 - v 0 1 * v 1 0) = 0 := by
        linear_combination v 1 1 * e0 - v 0 1 * e1
      exact (mul_eq_zero.1 this).resolve_right hdet
    · have : p 1 * (v 0 0 * v 1 1 - v 0 1 * v 1 0) = 0 := by
        linear_combination v 0 0 * e1 - v 1 0 * e0
      exact (mul_eq_zero.1 this).resolve_right hdet

lemma locus3 {v : Fin 3 → Fin 3 → k} (hv : LinearIndependent k v) : LocusInE3Line v := by
  intro p hp
  have hspan := hv.span_eq_top_of_card_eq_finrank (by simp)
  let f : (Fin 3 → k) →ₗ[k] k :=
    { toFun := fun q => ∑ j, q j * p j
      map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [mul_assoc, Finset.mul_sum] }
  have hf : f = 0 := LinearMap.ext_on_range hspan (fun i => by simp [f, hp i])
  have h0 := LinearMap.congr_fun hf (Pi.single 0 1)
  have h1 := LinearMap.congr_fun hf (Pi.single 1 1)
  simp [f, Fin.sum_univ_three] at h0 h1
  exact ⟨h0, h1⟩

/-! ## P4: regular sequences over a ring acting on itself -/

lemma smulReg_quot_iff {R : Type*} [CommRing R] (I : Ideal R) (r : R) :
    IsSMulRegular (R ⧸ (I • ⊤ : Submodule R R)) r ↔ ∀ y : R, r * y ∈ I → y ∈ I := by
  have key : (I • ⊤ : Submodule R R) = I := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  constructor
  · intro H y hy
    have h1 : r • (Submodule.Quotient.mk y : R ⧸ (I • ⊤ : Submodule R R)) = r • 0 := by
      rw [smul_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, key]
      simpa using hy
    have := H h1
    rw [← Submodule.Quotient.mk_zero, Submodule.Quotient.eq, sub_zero, key] at this
    exact this
  · intro H a b hab
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    change r • _ = r • _ at hab
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
      key] at hab
    rw [Submodule.Quotient.eq, key]
    apply H
    simpa [mul_sub] using hab

lemma isRegular_iff' {R : Type*} [CommRing R] (rs : List R) :
    RingTheory.Sequence.IsRegular R rs ↔
      (∀ i (h : i < rs.length), ∀ y : R,
        rs[i] * y ∈ Ideal.ofList (rs.take i) → y ∈ Ideal.ofList (rs.take i)) ∧
      Ideal.ofList rs ≠ ⊤ := by
  rw [RingTheory.Sequence.isRegular_iff, RingTheory.Sequence.isWeaklyRegular_iff]
  refine and_congr ?_ ?_
  · exact forall_congr' fun i => forall_congr' fun h => smulReg_quot_iff _ _
  · rw [Ideal.smul_eq_mul, Ideal.mul_top, ne_comm]

/-! ## M: statements in k[Σ] -/

lemma cvec_ne {c : Fin 3 → k} (hc : c ≠ 0) : ¬(c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0) := by
  rintro ⟨h0, h1, h2⟩
  apply hc
  funext i
  fin_cases i <;> simp [h0, h1, h2]

lemma cvec_neB {c : Fin 3 → k} (hc : c ≠ 0) : ¬(-c 0 = 0 ∧ -c 1 = 0 ∧ c 2 = 0) := by
  simpa only [neg_eq_zero] using cvec_ne hc

lemma cind {c d : Fin 3 → k} (hind : ∀ κ : k, d ≠ κ • c) :
    ∀ κ : k, ¬(d 0 = κ * c 0 ∧ d 1 = κ * c 1 ∧ d 2 = κ * c 2) := by
  rintro κ ⟨h0, h1, h2⟩
  apply hind κ
  funext i
  fin_cases i <;> simp [h0, h1, h2]

lemma cindB {c d : Fin 3 → k} (hind : ∀ κ : k, d ≠ κ • c) :
    ∀ κ : k, ¬(-d 0 = κ * -c 0 ∧ -d 1 = κ * -c 1 ∧ d 2 = κ * c 2) := by
  rintro κ ⟨h0, h1, h2⟩
  exact cind hind κ ⟨by linear_combination -h0, by linear_combination -h1, h2⟩

lemma piA_F_ne {c : Fin 3 → k} (hc : c ≠ 0) : piA (F c) ≠ 0 := by
  rw [piA_F]; exact lin_ne_zero (by decide) (by decide) (by decide) (cvec_ne hc)

lemma piB_F_ne {c : Fin 3 → k} (hc : c ≠ 0) : piB (F c) ≠ 0 := by
  rw [piB_F]; exact lin_ne_zero (by decide) (by decide) (by decide) (cvec_neB hc)

lemma nzd (c : Fin 3 → k) (hc : c ≠ 0) (y : SR k) (h : formImage c * y = 0) : y = 0 := by
  obtain ⟨Y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [formImage_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, mem_srIdeal_iff] at h
  simp only [map_mul] at h
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_srIdeal_iff]
  exact ⟨(mul_eq_zero.mp h.1).resolve_left (piA_F_ne hc),
    (mul_eq_zero.mp h.2).resolve_left (piB_F_ne hc)⟩

lemma good2 (c d : Fin 3 → k) (hc : c ≠ 0) (hind : ∀ κ : k, d ≠ κ • c)
    (h2 : c 2 ≠ 0 ∨ d 2 ≠ 0) (y : SR k) (h : formImage d * y ∈ Ideal.span {formImage c}) :
    y ∈ Ideal.span {formImage c} := by
  obtain ⟨Y, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp h
  obtain ⟨S, rfl⟩ := Ideal.Quotient.mk_surjective s
  rw [formImage_eq, formImage_eq, ← map_mul, ← map_mul, Ideal.Quotient.eq, mem_srIdeal_iff] at hs
  simp only [map_sub, map_mul, sub_eq_zero] at hs
  obtain ⟨hsA, hsB⟩ := hs
  have hA := piA_F_ne hc
  have hB := piB_F_ne hc
  -- A side
  have hdA : piA (F c) ∣ piA Y := by
    have := lin_dvd (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide) (cvec_ne hc)
      (cind hind) (y := piA Y) (by
        rw [← piA_F, ← piA_F]; exact ⟨piA S, by rw [← hsA]; ring⟩)
    rwa [← piA_F] at this
  obtain ⟨U, hU⟩ := hdA
  have hU' : piA Y = piA (F c) * piA U := by
    have := congrArg piA hU; rwa [piA_piA, map_mul, piA_piA] at this
  have hSA : piA S = piA (F d) * piA U := by
    apply mul_right_cancel₀ hA
    rw [hsA, hU']; ring
  -- B side
  have hdB : piB (F c) ∣ piB Y := by
    have := lin_dvd (i := 3) (j := 4) (l := 2) (by decide) (by decide) (by decide) (cvec_neB hc)
      (cindB hind) (y := piB Y) (by
        rw [← piB_F, ← piB_F]; exact ⟨piB S, by rw [← hsB]; ring⟩)
    rwa [← piB_F] at this
  obtain ⟨V, hV⟩ := hdB
  have hV' : piB Y = piB (F c) * piB V := by
    have := congrArg piB hV; rwa [piB_piB, map_mul, piB_piB] at this
  have hSB : piB S = piB (F d) * piB V := by
    apply mul_right_cancel₀ hB
    rw [hsB, hV']; ring
  -- C line
  have eC1 : piC Y = C (c 2) * X 2 * piC U := by
    have := congrArg piC hU'; rwa [piC_piA, map_mul, piC_piA, piC_piA, piC_F] at this
  have eC2 : piC Y = C (c 2) * X 2 * piC V := by
    have := congrArg piC hV'; rwa [piC_piB, map_mul, piC_piB, piC_piB, piC_F] at this
  have eC3 : piC S = C (d 2) * X 2 * piC U := by
    have := congrArg piC hSA; rwa [piC_piA, map_mul, piC_piA, piC_piA, piC_F] at this
  have eC4 : piC S = C (d 2) * X 2 * piC V := by
    have := congrArg piC hSB; rwa [piC_piB, map_mul, piC_piB, piC_piB, piC_F] at this
  have hUV : piC U = piC V := by
    rcases h2 with h2 | h2
    · exact mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr h2) (X_ne_zero _)) (eC1.symm.trans eC2)
    · exact mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr h2) (X_ne_zero _)) (eC3.symm.trans eC4)
  refine Ideal.mem_span_singleton'.mpr ⟨Ideal.Quotient.mk _ (piA U + piB V - piC U), ?_⟩
  rw [formImage_eq, ← map_mul, Ideal.Quotient.eq, mem_srIdeal_iff]
  simp only [map_sub, map_mul, map_add, piA_piA, piA_piB, piA_piC, piB_piA, piB_piB, piB_piC]
  rw [hU', hV', hUV]
  constructor <;> ring


noncomputable def dualHom (u w : k) : SR k →ₐ[k] DualNumber k :=
  Ideal.Quotient.liftₐ (srIdeal k)
    (aeval ![u • DualNumber.eps, w • DualNumber.eps, 0, u • DualNumber.eps, w • DualNumber.eps])
    (by
      have hle : srIdeal k ≤ RingHom.ker (aeval (R := k) ![u • DualNumber.eps, w • DualNumber.eps,
          (0 : DualNumber k), u • DualNumber.eps, w • DualNumber.eps]).toRingHom := by
        refine Ideal.span_le.mpr ?_
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl | rfl <;>
          simp [SetLike.mem_coe, RingHom.mem_ker]
      intro a ha
      exact hle ha)

lemma dualHom_mk (u w : k) (p : MvPolynomial (Fin 5) k) :
    dualHom u w (Ideal.Quotient.mk (srIdeal k) p) =
      aeval ![u • DualNumber.eps, w • DualNumber.eps, 0, u • DualNumber.eps, w • DualNumber.eps] p :=
  rfl

lemma dualHom_span (u w : k) (s : Set (SR k)) (hs : s ⊆ Set.range formImage) (x : SR k)
    (hx : x ∈ Ideal.span s) : dualHom u w x = 0 := by
  have hle : Ideal.span s ≤ RingHom.ker (dualHom u w).toRingHom := by
    refine Ideal.span_le.mpr ?_
    intro y hy
    obtain ⟨c, rfl⟩ := hs hy
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [formImage_eq, dualHom_mk]
    simp [F]
  exact hle hx

lemma witness_not_mem (s : Set (SR k)) (hs : s ⊆ Set.range formImage) (α β : k)
    (hαβ : ¬(α = 0 ∧ β = 0)) :
    Ideal.Quotient.mk (srIdeal k) (C α * X 0 + C β * X 1) ∉ Ideal.span s := by
  intro h
  have key : ∀ u w : k, α * u + β * w = 0 := by
    intro u w
    have h1 := dualHom_span u w s hs _ h
    rw [dualHom_mk] at h1
    have h2 := congrArg TrivSqZeroExt.snd h1
    simpa [Algebra.smul_def, smul_smul, TrivSqZeroExt.algebraMap_eq_inl] using h2
  by_cases ha : α = 0
  · have hb : β ≠ 0 := fun hb => hαβ ⟨ha, hb⟩
    have := key 0 1
    simp at this
    exact hb this
  · have := key 1 0
    simp at this
    exact ha this

noncomputable def zeroHom : SR k →ₐ[k] k :=
  Ideal.Quotient.liftₐ (srIdeal k) (aeval (fun _ => (0 : k)))
    (by
      have hle : srIdeal k ≤ RingHom.ker (aeval (R := k) (fun _ : Fin 5 => (0 : k))).toRingHom := by
        refine Ideal.span_le.mpr ?_
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> simp [SetLike.mem_coe, RingHom.mem_ker]
      intro a ha
      exact hle ha)

lemma forms_span_ne_top (s : Set (SR k)) (hs : s ⊆ Set.range formImage) :
    Ideal.span s ≠ ⊤ := by
  intro htop
  have hle : Ideal.span s ≤ RingHom.ker (zeroHom (k := k)).toRingHom := by
    refine Ideal.span_le.mpr ?_
    intro y hy
    obtain ⟨c, rfl⟩ := hs hy
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [formImage_eq]
    show aeval (fun _ => (0 : k)) (F c) = 0
    simp [F]
  have h1 : (1 : SR k) ∈ RingHom.ker (zeroHom (k := k)).toRingHom := hle (htop ▸ Submodule.mem_top)
  simp [RingHom.mem_ker] at h1

lemma mk_eq_of_pi (p q : MvPolynomial (Fin 5) k) (hA : piA p = piA q) (hB : piB p = piB q) :
    Ideal.Quotient.mk (srIdeal k) p = Ideal.Quotient.mk (srIdeal k) q := by
  rw [Ideal.Quotient.eq, mem_srIdeal_iff]
  exact ⟨by rw [map_sub, hA, sub_self], by rw [map_sub, hB, sub_self]⟩

lemma bad2 (c d : Fin 3 → k) (hc2 : c 2 = 0) (hd2 : d 2 = 0) :
    formImage d * Ideal.Quotient.mk (srIdeal k) (C (c 0) * X 0 + C (c 1) * X 1) ∈
      Ideal.span {formImage c} := by
  rw [Ideal.mem_span_singleton']
  refine ⟨Ideal.Quotient.mk (srIdeal k) (C (d 0) * X 0 + C (d 1) * X 1), ?_⟩
  rw [formImage_eq, formImage_eq, ← map_mul, ← map_mul]
  apply mk_eq_of_pi
  · simp [piA, F, hc2, hd2]
    try ring
  · simp [piB, F, hc2, hd2]

lemma bad3_aux (c d e : Fin 3 → k) (hc : c 2 ≠ 0) :
    formImage e * Ideal.Quotient.mk (srIdeal k)
      (C (d 2 * c 0 - c 2 * d 0) * X 0 + C (d 2 * c 1 - c 2 * d 1) * X 1) ∈
      Ideal.span {formImage c, formImage d} := by
  set y : MvPolynomial (Fin 5) k :=
    C (d 2 * c 0 - c 2 * d 0) * X 0 + C (d 2 * c 1 - c 2 * d 1) * X 1 with hy
  set mu : MvPolynomial (Fin 5) k :=
    C (c 2 * e 0 - e 2 * c 0) * X 0 + C (c 2 * e 1 - e 2 * c 1) * X 1 with hmu
  have hmem : Ideal.Quotient.mk (srIdeal k) (C (c 2) * (F e * y)) ∈
      Ideal.span {formImage c, formImage d} := by
    rw [Ideal.mem_span_pair]
    refine ⟨Ideal.Quotient.mk (srIdeal k) (C (e 2) * y + C (d 2) * mu),
      Ideal.Quotient.mk (srIdeal k) (-(C (c 2) * mu)), ?_⟩
    rw [formImage_eq, formImage_eq, ← map_mul, ← map_mul, ← map_add]
    apply mk_eq_of_pi
    · simp [piA, F, hy, hmu]; ring
    · simp [piB, F, hy, hmu]
  have : formImage e * Ideal.Quotient.mk (srIdeal k) y =
      Ideal.Quotient.mk (srIdeal k) (C (c 2)⁻¹) *
        Ideal.Quotient.mk (srIdeal k) (C (c 2) * (F e * y)) := by
    rw [formImage_eq, ← map_mul, ← map_mul, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1,
      one_mul]
  rw [this]
  exact Ideal.mul_mem_left _ _ hmem

lemma bad3 (c d e : Fin 3 → k) (h2 : c 2 ≠ 0 ∨ d 2 ≠ 0) :
    formImage e * Ideal.Quotient.mk (srIdeal k)
      (C (d 2 * c 0 - c 2 * d 0) * X 0 + C (d 2 * c 1 - c 2 * d 1) * X 1) ∈
      Ideal.span {formImage c, formImage d} := by
  rcases h2 with hc | hd
  · exact bad3_aux c d e hc
  · have h := bad3_aux d c e hd
    rw [Set.pair_comm]
    have heq : C (d 2 * c 0 - c 2 * d 0) * X 0 + C (d 2 * c 1 - c 2 * d 1) * X 1 =
        -(C (c 2 * d 0 - d 2 * c 0) * X 0 + C (c 2 * d 1 - d 2 * c 1) * X 1 :
          MvPolynomial (Fin 5) k) := by
      simp only [map_sub, map_mul]; ring
    have h2 := neg_mem h
    convert h2 using 1
    rw [heq, map_neg]
    ring

/-! ## Final assembly -/

lemma ofList_ofFn_eq {R : Type*} [CommRing R] {n : ℕ} (f : Fin n → R) :
    Ideal.ofList (List.ofFn f) = Ideal.span (Set.range f) :=
  congrArg Ideal.span (Set.ext fun _ => List.mem_ofFn)

lemma ofList_pair {R : Type*} [CommRing R] (a b : R) :
    Ideal.ofList [a, b] = Ideal.span {a, b} :=
  congrArg Ideal.span (Set.ext fun _ => by simp)

lemma ne_top_ofFn {n : ℕ} (v : Fin n → Fin 3 → k) :
    Ideal.ofList (List.ofFn fun i => formImage (v i)) ≠ ⊤ := by
  rw [ofList_ofFn_eq]
  exact forms_span_ne_top _ (by rintro _ ⟨i, rfl⟩; exact ⟨v i, rfl⟩)

lemma ne00 {c : Fin 3 → k} (hc : c ≠ 0) (h2 : c 2 = 0) : ¬(c 0 = 0 ∧ c 1 = 0) := by
  rintro ⟨h0, h1⟩
  apply hc
  funext j
  fin_cases j <;> simp [h0, h1, h2]

lemma case0 (v : Fin 0 → Fin 3 → k) :
    RingTheory.Sequence.IsRegular (SR k) (List.ofFn fun i => formImage (v i)) ↔
      ¬LocusInE3Line v := by
  rw [isRegular_iff']
  refine ⟨fun _ h => ?_, fun _ => ⟨fun i hi => by simp at hi, ne_top_ofFn v⟩⟩
  have := h ![1, 0, 0] (fun i => i.elim0)
  simp at this

lemma case1 (v : Fin 1 → Fin 3 → k) (hv : LinearIndependent k v) :
    RingTheory.Sequence.IsRegular (SR k) (List.ofFn fun i => formImage (v i)) ↔
      ¬LocusInE3Line v := by
  rw [isRegular_iff']
  refine iff_of_true ⟨?_, ne_top_ofFn v⟩ (locus1 hv)
  have hl : (List.ofFn fun i => formImage (v i)) = [formImage (v 0)] := by
    simp [List.ofFn_succ]
  rw [hl]
  intro i hi y hy
  simp only [List.length_cons, List.length_nil] at hi
  interval_cases i
  simp only [List.take_zero, Ideal.ofList_nil, Ideal.mem_bot, List.getElem_cons_zero] at hy ⊢
  exact nzd _ (indep1 hv) y hy

lemma case2 (v : Fin 2 → Fin 3 → k) (hv : LinearIndependent k v) :
    RingTheory.Sequence.IsRegular (SR k) (List.ofFn fun i => formImage (v i)) ↔
      ¬LocusInE3Line v := by
  rw [isRegular_iff', locus2 hv]
  have hl : (List.ofFn fun i => formImage (v i)) = [formImage (v 0), formImage (v 1)] := by
    simp [List.ofFn_succ]
  have hne := ne_top_ofFn v
  rw [hl] at hne ⊢
  obtain ⟨hc, hind⟩ := indep2 hv
  by_cases h2 : v 0 2 = 0 ∧ v 1 2 = 0
  · refine iff_of_false ?_ (not_not.2 h2)
    rintro ⟨H, -⟩
    have := H 1 (by simp) _ (by simpa [Ideal.ofList_singleton] using bad2 (v 0) (v 1) h2.1 h2.2)
    simp only [List.take_succ_cons, List.take_zero, Ideal.ofList_singleton] at this
    exact witness_not_mem {formImage (v 0)} (by simp) _ _ (ne00 hc h2.1) this
  · refine iff_of_true ⟨?_, hne⟩ h2
    have h2' : v 0 2 ≠ 0 ∨ v 1 2 ≠ 0 := by tauto
    intro i hi y hy
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i
    · simp only [List.take_zero, Ideal.ofList_nil, Ideal.mem_bot, List.getElem_cons_zero]
        at hy ⊢
      exact nzd _ hc y hy
    · simp only [List.take_succ_cons, List.take_zero, Ideal.ofList_singleton,
        List.getElem_cons_succ, List.getElem_cons_zero] at hy ⊢
      exact good2 _ _ hc hind h2' y hy

lemma case3 (v : Fin 3 → Fin 3 → k) (hv : LinearIndependent k v) :
    RingTheory.Sequence.IsRegular (SR k) (List.ofFn fun i => formImage (v i)) ↔
      ¬LocusInE3Line v := by
  rw [isRegular_iff']
  refine iff_of_false ?_ (not_not.2 (locus3 hv))
  have hl : (List.ofFn fun i => formImage (v i)) =
      [formImage (v 0), formImage (v 1), formImage (v 2)] := by
    simp [List.ofFn_succ]
  rw [hl]
  rintro ⟨H, -⟩
  obtain ⟨hc, hind⟩ := indep3_12 hv
  by_cases h2 : v 0 2 = 0 ∧ v 1 2 = 0
  · have := H 1 (by simp) _ (by simpa [Ideal.ofList_singleton] using bad2 (v 0) (v 1) h2.1 h2.2)
    simp only [List.take_succ_cons, List.take_zero, Ideal.ofList_singleton] at this
    exact witness_not_mem {formImage (v 0)} (by simp) _ _ (ne00 hc h2.1) this
  · have h2' : v 0 2 ≠ 0 ∨ v 1 2 ≠ 0 := by tauto
    have := H 2 (by simp) _ (by
      simp only [List.take_succ_cons, List.take_zero, ofList_pair, List.getElem_cons_succ,
        List.getElem_cons_zero]
      exact bad3 (v 0) (v 1) (v 2) h2')
    simp only [List.take_succ_cons, List.take_zero, ofList_pair] at this
    refine witness_not_mem {formImage (v 0), formImage (v 1)} ?_ _ _ (ell_ne hc hind h2') this
    rintro _ (rfl | rfl) <;> exact ⟨_, rfl⟩

end OMA.P_mo_504129

theorem OMA.solution : type_of% @OMA.S_mo_504129.main := by
  intro k _ m v hv
  have hm := OMA.P_mo_504129.card_le hv
  interval_cases m
  · exact OMA.P_mo_504129.case0 v
  · exact OMA.P_mo_504129.case1 v hv
  · exact OMA.P_mo_504129.case2 v hv
  · exact OMA.P_mo_504129.case3 v hv
