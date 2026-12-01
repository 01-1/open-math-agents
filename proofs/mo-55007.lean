import OMAStatements.S_mo_55007

open scoped BigOperators

namespace OMA.S_mo_55007_Proof

open OMA.S_mo_55007

section RootOfUnity

noncomputable def omega (M : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / M)

lemma omega_pow_M {M : ℕ} (hM : 0 < M) : omega M ^ M = 1 := by
  unfold omega
  rw [← Complex.exp_nat_mul]
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [mul_div_cancel₀ _ hM0]
  exact Complex.exp_two_pi_mul_I

lemma omega_pow_mod {M : ℕ} (hM : 0 < M) (n : ℕ) : omega M ^ (n % M) = omega M ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n M]
  rw [pow_add, pow_mul, omega_pow_M hM, one_pow, one_mul]

noncomputable def omegaZ (M : ℕ) (a : ZMod M) : ℂ := omega M ^ a.val

lemma omegaZ_zero (M : ℕ) : omegaZ M 0 = 1 := by
  simp [omegaZ]

lemma omegaZ_add {M : ℕ} (hM : 0 < M) (a b : ZMod M) :
    omegaZ M (a + b) = omegaZ M a * omegaZ M b := by
  have : NeZero M := ⟨hM.ne'⟩
  unfold omegaZ
  rw [ZMod.val_add, omega_pow_mod hM, pow_add]

lemma omegaZ_neg {M : ℕ} (hM : 0 < M) (a : ZMod M) :
    omegaZ M (-a) = (omegaZ M a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← omegaZ_add hM, neg_add_cancel, omegaZ_zero]

lemma omegaZ_natCast_mul {M : ℕ} (hM : 0 < M) (x : ZMod M) (n : ℕ) :
    omegaZ M (x * (n : ZMod M)) = omegaZ M x ^ n := by
  induction n with
  | zero => simp [omegaZ_zero]
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one, omegaZ_add hM, ih, pow_succ]

lemma omegaZ_mul_val {M : ℕ} (hM : 0 < M) (x a : ZMod M) :
    omegaZ M (x * a) = omegaZ M x ^ a.val := by
  have : NeZero M := ⟨hM.ne'⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  exact omegaZ_natCast_mul hM x a.val

lemma sum_omegaZ_mul {M : ℕ} [NeZero M] (hM : 0 < M) (d : ZMod M) :
    ∑ x : ZMod M, omegaZ M (x * d) = if d = 0 then (M : ℂ) else 0 := by
  by_cases hd : d = 0
  · subst hd
    simp [omegaZ_zero, ZMod.card]
  · rw [if_neg hd]
    have hd_ne : omegaZ M d ≠ 1 := by
      unfold omegaZ omega
      rw [← Complex.exp_nat_mul]
      have heq : (d.val : ℂ) * (2 * Real.pi * Complex.I / M) =
          (((d.val : ℝ) / M : ℝ) * (2 * Real.pi) : ℝ) * Complex.I := by
        push_cast; ring
      rw [heq, ne_eq, Complex.exp_eq_one_iff]
      rintro ⟨k, hk⟩
      have hre : ((d.val : ℝ) / M) * (2 * Real.pi) = k * (2 * Real.pi) := by
        have := congrArg Complex.im hk
        simpa using this
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hk_eq : (d.val : ℝ) / M = k := mul_right_cancel₀ hpi hre
      have hpos : (0 : ℝ) < (d.val : ℝ) / M :=
        div_pos (Nat.cast_pos.mpr (ZMod.val_pos.mpr hd)) (Nat.cast_pos.mpr hM)
      have hlt : (d.val : ℝ) / M < 1 := by
        rw [div_lt_one (Nat.cast_pos.mpr hM)]
        exact Nat.cast_lt.mpr (ZMod.val_lt d)
      have hk0 : (0 : ℝ) < k := hk_eq ▸ hpos
      have hk1 : (k : ℝ) < 1 := hk_eq ▸ hlt
      have hk_int0 : (0 : ℤ) < k := by exact_mod_cast hk0
      have hk_int1 : k < (1 : ℤ) := by exact_mod_cast hk1
      omega
    have hsum : ∑ x : ZMod M, omegaZ M (x * d) =
        ∑ j ∈ Finset.range M, omegaZ M d ^ j := by
      refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
      · intro x _; exact Finset.mem_range.mpr (ZMod.val_lt x)
      · intro x _ y _ hxy; exact ZMod.val_injective M hxy
      · intro j hj
        refine ⟨(j : ZMod M), Finset.mem_univ _, ?_⟩
        exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)
      · intro x _
        rw [mul_comm, omegaZ_mul_val hM d x]
    rw [hsum]
    have hpowM : omegaZ M d ^ M = 1 := by
      rw [← omegaZ_natCast_mul hM d M, ZMod.natCast_self, mul_zero, omegaZ_zero]
    have hgeom := mul_geom_sum (omegaZ M d) M
    rw [hpowM, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hd_ne)

end RootOfUnity

section EvalAlgebra

noncomputable def charHom {M k : ℕ} (hM : 0 < M) (x : Fin k → ZMod M) :
    Multiplicative (Fin k → ZMod M) →* ℂ where
  toFun a := ∏ i : Fin k, omegaZ M (x i * Multiplicative.toAdd a i)
  map_one' := by simp [omegaZ_zero]
  map_mul' a b := by
    simp only [toAdd_mul, Pi.add_apply, mul_add, omegaZ_add hM, Finset.prod_mul_distrib]

noncomputable def evalHom {M k : ℕ} (hM : 0 < M) (x : Fin k → ZMod M) :
    R M k →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (Fin k → ZMod M) (charHom hM x)

lemma evalHom_single {M k : ℕ} (hM : 0 < M) (x a : Fin k → ZMod M) (c : ℂ) :
    evalHom hM x (AddMonoidAlgebra.single a c) = c * ∏ i : Fin k, omegaZ M (x i * a i) := by
  simp [evalHom, AddMonoidAlgebra.lift_single, charHom, smul_eq_mul]

lemma coeff_finset_sum {M k : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → R M k) (a : Fin k → ZMod M) :
    (∑ i ∈ s, g i).coeff a = ∑ i ∈ s, (g i).coeff a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, AddMonoidAlgebra.coeff_add]
    change (g i).coeff a + (∑ x ∈ s, g x).coeff a = (g i).coeff a + ∑ x ∈ s, (g x).coeff a
    rw [ih]

lemma eq_sum_single {M k : ℕ} [NeZero M] (f : R M k) :
    f = ∑ a : Fin k → ZMod M, AddMonoidAlgebra.single a (f.coeff a) := by
  ext b
  rw [coeff_finset_sum]
  change f.coeff b = ∑ a : Fin k → ZMod M, (AddMonoidAlgebra.single a (f.coeff a)).coeff b
  simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

lemma evalHom_apply {M k : ℕ} [NeZero M] (hM : 0 < M) (x : Fin k → ZMod M) (f : R M k) :
    evalHom hM x f = ∑ a : Fin k → ZMod M, f.coeff a * ∏ i : Fin k, omegaZ M (x i * a i) := by
  conv_lhs => rw [eq_sum_single f]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact evalHom_single hM x a (f.coeff a)

lemma fourier_inversion {M k : ℕ} [NeZero M] (hM : 0 < M) (f : R M k) (b : Fin k → ZMod M) :
    ∑ x : Fin k → ZMod M, evalHom hM x f * ∏ i : Fin k, omegaZ M (-(x i * b i)) =
      (M : ℂ) ^ k * f.coeff b := by
  simp_rw [evalHom_apply hM, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ a : Fin k → ZMod M,
      ∑ x : Fin k → ZMod M, f.coeff a * (∏ i : Fin k, omegaZ M (x i * a i)) *
        (∏ i : Fin k, omegaZ M (-(x i * b i))) =
      if a = b then (M : ℂ) ^ k * f.coeff b else 0 := by
    intro a
    have hterm : ∀ x : Fin k → ZMod M,
        f.coeff a * (∏ i : Fin k, omegaZ M (x i * a i)) *
          (∏ i : Fin k, omegaZ M (-(x i * b i))) =
        f.coeff a * ∏ i : Fin k, omegaZ M (x i * (a i - b i)) := by
      intro x
      rw [mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← omegaZ_add hM]
      congr 1
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hprod : ∑ x : Fin k → ZMod M, ∏ i : Fin k, omegaZ M (x i * (a i - b i)) =
        ∏ i : Fin k, ∑ z : ZMod M, omegaZ M (z * (a i - b i)) := by
      symm
      exact Fintype.prod_sum (fun i z => omegaZ M (z * (a i - b i)))
    rw [hprod]
    simp_rw [sum_omegaZ_mul hM, sub_eq_zero]
    by_cases hab : a = b
    · subst hab
      simp [Finset.prod_const, mul_comm]
    · rw [if_neg hab]
      obtain ⟨i0, hi0⟩ : ∃ i0, a i0 ≠ b i0 := Function.ne_iff.mp hab
      have hzero : ∏ i : Fin k, (if a i = b i then (M : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i0) (if_neg hi0)
      rw [hzero, mul_zero]
  rw [Finset.sum_congr rfl (fun a _ => hinner a), Finset.sum_ite_eq']
  simp

lemma evalHom_injective {M k : ℕ} [NeZero M] (hM : 0 < M) :
    Function.Injective (fun f : R M k => fun x => evalHom hM x f) := by
  intro f g hfg
  ext b
  have hdiff : ∀ x, evalHom hM x (f - g) = 0 := fun x => by
    rw [map_sub, sub_eq_zero]
    exact congrFun hfg x
  have h0 := fourier_inversion hM (f - g) b
  simp only [hdiff, zero_mul, Finset.sum_const_zero] at h0
  have hMk : (M : ℂ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hM.ne')
  have hdb : (f - g).coeff b = 0 := (mul_eq_zero.mp h0.symm).resolve_left hMk
  simpa [sub_eq_zero] using hdb

def permFunEquiv {k : ℕ} (α : Type*) (σ : Equiv.Perm (Fin k)) :
    (Fin k → α) ≃ (Fin k → α) where
  toFun a := a ∘ σ
  invFun b := b ∘ σ.symm
  left_inv a := by ext i; simp
  right_inv b := by ext i; simp

lemma evalHom_comp_perm {M k : ℕ} [NeZero M] (hM : 0 < M) (f : R M k)
    (hf : Antisym M k f) (x : Fin k → ZMod M) (σ : Equiv.Perm (Fin k)) :
    evalHom hM (x ∘ σ) f = ((Equiv.Perm.sign σ : ℤ) : ℂ) * evalHom hM x f := by
  have hprod : ∀ a : Fin k → ZMod M,
      (∏ i : Fin k, omegaZ M (x (σ i) * a i)) =
      ∏ j : Fin k, omegaZ M (x j * a (σ.symm j)) := fun a =>
    Fintype.prod_equiv σ (fun i => omegaZ M (x (σ i) * a i))
      (fun j => omegaZ M (x j * a (σ.symm j))) (fun i => by simp)
  rw [evalHom_apply hM, evalHom_apply hM]
  have hf1 : ∑ a : Fin k → ZMod M, f.coeff a * ∏ i : Fin k, omegaZ M ((x ∘ σ) i * a i) =
      ∑ a : Fin k → ZMod M, f.coeff a * ∏ j : Fin k, omegaZ M (x j * a (σ.symm j)) := by
    refine Fintype.sum_congr _ _ fun a => ?_
    simp_rw [Function.comp_apply, hprod]
  rw [hf1, Finset.mul_sum]
  refine Fintype.sum_equiv (permFunEquiv (ZMod M) σ.symm) _ _ fun a => ?_
  simp only [permFunEquiv, Equiv.coe_fn_mk, Equiv.symm_symm]
  have ha' : f.coeff a = ((Equiv.Perm.sign σ : ℤ) : ℂ) * f.coeff (a ∘ σ.symm) := by
    have := hf σ (a ∘ σ.symm)
    have hcomp : (a ∘ σ.symm) ∘ σ = a := by ext i; simp
    rw [hcomp] at this
    exact this
  rw [ha', mul_assoc]
  rfl

lemma antisym_of_eval {M k : ℕ} [NeZero M] (hM : 0 < M) (f : R M k)
    (hf : ∀ (σ : Equiv.Perm (Fin k)) (x : Fin k → ZMod M),
      evalHom hM (x ∘ σ) f = ((Equiv.Perm.sign σ : ℤ) : ℂ) * evalHom hM x f) :
    Antisym M k f := by
  intro σ a
  have hMk : (M : ℂ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hM.ne')
  apply mul_left_cancel₀ hMk
  rw [← fourier_inversion hM f (a ∘ σ)]
  have h1 : ∀ x : Fin k → ZMod M,
      (∏ i : Fin k, omegaZ M (-(x i * (a ∘ σ) i))) =
      ∏ j : Fin k, omegaZ M (-(x (σ.symm j) * a j)) := fun x =>
    Fintype.prod_equiv σ (fun i => omegaZ M (-(x i * a (σ i))))
      (fun j => omegaZ M (-(x (σ.symm j) * a j))) (fun i => by simp)
  simp_rw [h1]
  have hsum : ∑ x : Fin k → ZMod M,
      evalHom hM x f * ∏ j : Fin k, omegaZ M (-(x (σ.symm j) * a j)) =
      ∑ y : Fin k → ZMod M,
        evalHom hM (y ∘ σ) f * ∏ j : Fin k, omegaZ M (-(y j * a j)) := by
    refine Fintype.sum_equiv (permFunEquiv (ZMod M) σ.symm) _ _ fun x => ?_
    simp [permFunEquiv, Function.comp_def]
  rw [hsum]
  simp_rw [hf σ, mul_assoc, ← Finset.mul_sum, fourier_inversion hM f a]
  ring

lemma antisym_mul_three {M N : ℕ} [NeZero M] (hM : 0 < M) {f g h : R M N}
    (hf : Antisym M N f) (hg : Antisym M N g) (hh : Antisym M N h) :
    Antisym M N (f * g * h) := by
  apply antisym_of_eval hM
  intro σ x
  simp only [map_mul]
  rw [evalHom_comp_perm hM f hf, evalHom_comp_perm hM g hg, evalHom_comp_perm hM h hh]
  have hs : (((Equiv.Perm.sign σ : ℤ) : ℂ)) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
  calc
    (((Equiv.Perm.sign σ : ℤ) : ℂ) * evalHom hM x f) *
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * evalHom hM x g) *
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * evalHom hM x h)
      = ((Equiv.Perm.sign σ : ℤ) : ℂ) ^ 2 * ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          (evalHom hM x f * evalHom hM x g * evalHom hM x h) := by ring
    _ = ((Equiv.Perm.sign σ : ℤ) : ℂ) * (evalHom hM x f * evalHom hM x g * evalHom hM x h) := by
          rw [hs, one_mul]

end EvalAlgebra

section SortedSetsAndDetPoly

def sortedFin (M k : ℕ) (E : Finset ℕ) (hE : E ∈ (Finset.range M).powersetCard k)
    (i : Fin k) : Fin M :=
  ⟨(E.sort (· ≤ ·))[i]'(by
      rw [Finset.length_sort, (Finset.mem_powersetCard.mp hE).2]
      exact i.isLt),
    Finset.mem_range.mp ((Finset.mem_powersetCard.mp hE).1
      ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)))⟩

lemma sortedFin_strictMono {M k : ℕ} {E : Finset ℕ}
    (hE : E ∈ (Finset.range M).powersetCard k) :
    StrictMono (sortedFin M k E hE) := by
  have hcard : E.card = k := (Finset.mem_powersetCard.mp hE).2
  let emb : Fin k ↪o ℕ := E.orderEmbOfFin hcard
  have heq : ∀ i : Fin k, (sortedFin M k E hE i : ℕ) = emb i := fun i => by
    change (E.sort (· ≤ ·))[i.val]'_ = E.orderEmbOfFin hcard i
    rw [Finset.orderEmbOfFin_apply]
    rfl
  intro i j hij
  change (sortedFin M k E hE i : ℕ) < (sortedFin M k E hE j : ℕ)
  rw [heq, heq]
  exact emb.strictMono hij

lemma sortedExp_eq_val {M k : ℕ} {E : Finset ℕ}
    (hE : E ∈ (Finset.range M).powersetCard k) (i : Fin k) :
    sortedExp M k E i = ((sortedFin M k E hE i : ℕ) : ZMod M) := by
  unfold sortedExp sortedFin
  have hlen : i.val < (E.sort (· ≤ ·)).length := by
    rw [Finset.length_sort, (Finset.mem_powersetCard.mp hE).2]
    exact i.isLt
  change (((E.sort (· ≤ ·))[i.val]?.getD 0 : ℕ) : ZMod M) = _
  rw [List.getElem?_eq_getElem hlen]
  rfl

lemma sortedExp_injective {M k : ℕ} {E : Finset ℕ}
    (hE : E ∈ (Finset.range M).powersetCard k) :
    Function.Injective (sortedExp M k E) := by
  intro i j hij
  rw [sortedExp_eq_val hE, sortedExp_eq_val hE] at hij
  have hi : (sortedFin M k E hE i : ℕ) < M := (sortedFin M k E hE i).isLt
  have hj : (sortedFin M k E hE j : ℕ) < M := (sortedFin M k E hE j).isLt
  have hval := congrArg ZMod.val hij
  rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hval
  exact (sortedFin_strictMono hE).injective (Fin.ext hval)

lemma sortedExp_image {M k : ℕ} {E : Finset ℕ}
    (hE : E ∈ (Finset.range M).powersetCard k) :
    Finset.univ.image (fun i : Fin k => (sortedExp M k E i).val) = E := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    rw [sortedExp_eq_val hE, ZMod.val_natCast_of_lt (sortedFin M k E hE i).isLt]
    exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  · intro hx
    have hx' : x ∈ E.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hx
    obtain ⟨idx, hidx, hval⟩ := List.mem_iff_getElem.mp hx'
    have hcard : idx < k := by
      rwa [Finset.length_sort, (Finset.mem_powersetCard.mp hE).2] at hidx
    refine ⟨⟨idx, hcard⟩, ?_⟩
    rw [sortedExp_eq_val hE, ZMod.val_natCast_of_lt (sortedFin M k E hE ⟨idx, hcard⟩).isLt]
    exact hval

lemma sortedExp_perm_image {M k : ℕ} {E : Finset ℕ}
    (hE : E ∈ (Finset.range M).powersetCard k) (σ : Equiv.Perm (Fin k)) :
    Finset.univ.image (fun i : Fin k => (sortedExp M k E (σ i)).val) = E := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    have h := Finset.mem_image_of_mem (fun j : Fin k => (sortedExp M k E j).val) (Finset.mem_univ (σ i))
    rwa [sortedExp_image hE] at h
  · intro hx
    have hx' : x ∈ Finset.univ.image (fun j : Fin k => (sortedExp M k E j).val) := by
      rwa [sortedExp_image hE]
    rcases Finset.mem_image.mp hx' with ⟨i, _, rfl⟩
    exact ⟨σ.symm i, by simp⟩

lemma sum_sortedFin_eq {M k : ℕ} {E : Finset ℕ}
    (hE : E ∈ (Finset.range M).powersetCard k) :
    ∑ j : Fin k, (sortedFin M k E hE j : ℕ) = ∑ e ∈ E, e := by
  refine Finset.sum_bij (fun j _ => (sortedFin M k E hE j : ℕ)) ?_ ?_ ?_ ?_
  · intro j _
    exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  · intro j₁ _ j₂ _ h
    exact (sortedFin_strictMono hE).injective (Fin.ext h)
  · intro e he
    have he' : e ∈ E.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr he
    obtain ⟨idx, hidx, hval⟩ := List.mem_iff_getElem.mp he'
    have hcard : idx < k := by rwa [Finset.length_sort, (Finset.mem_powersetCard.mp hE).2] at hidx
    exact ⟨⟨idx, hcard⟩, Finset.mem_univ _, hval⟩
  · intro j _; rfl

lemma antisym_eq_sum_detPoly {M N : ℕ} [NeZero M] (_hM : 0 < M) (f : R M N) (hf : Antisym M N f) :
    f = ∑ E ∈ (Finset.range M).powersetCard N,
      (f.coeff (sortedExp M N E)) • detPoly M N E := by
  ext a
  rw [coeff_finset_sum]
  have hdet_coeff : ∀ E ∈ (Finset.range M).powersetCard N,
      (detPoly M N E).coeff a =
        ∑ σ : Equiv.Perm (Fin N),
          if sortedExp M N E ∘ σ = a then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 0 := by
    intro E _
    unfold detPoly
    rw [coeff_finset_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Finsupp.single_apply, eq_comm]
  by_cases ha : Function.Injective a
  · let E : Finset ℕ := Finset.univ.image (fun i => (a i).val)
    have hE_sub : E ⊆ Finset.range M := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact Finset.mem_range.mpr (ZMod.val_lt (a i))
    have ha_val_inj : Function.Injective (fun i : Fin N => (a i).val) :=
      fun i j h => ha (ZMod.val_injective M h)
    have hE_card : E.card = N := by
      rw [Finset.card_image_of_injective _ ha_val_inj, Finset.card_fin]
    have hE : E ∈ (Finset.range M).powersetCard N :=
      Finset.mem_powersetCard.mpr ⟨hE_sub, hE_card⟩
    let toE : Fin N ≃ ↥E := Equiv.ofBijective
      (fun i => ⟨(a i).val, Finset.mem_image_of_mem (fun j : Fin N => (a j).val) (Finset.mem_univ i)⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun i j h => ha_val_inj (congrArg Subtype.val h), by simp [hE_card]⟩)
    have hsorted_mem : ∀ i : Fin N, (sortedExp M N E i).val ∈ E := fun i => by
      have h := Finset.mem_image_of_mem (fun j : Fin N => (sortedExp M N E j).val) (Finset.mem_univ i)
      rwa [sortedExp_image hE] at h
    let toSortedE : Fin N ≃ ↥E := Equiv.ofBijective
      (fun i => ⟨(sortedExp M N E i).val, hsorted_mem i⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun i j h => sortedExp_injective hE (ZMod.val_injective M (congrArg Subtype.val h)),
          by simp [hE_card]⟩)
    let τ : Equiv.Perm (Fin N) := toE.trans toSortedE.symm
    have hτ : sortedExp M N E ∘ τ = a := by
      ext i
      apply ZMod.val_injective M
      have hsub : toSortedE (τ i) = toE i := by
        dsimp [τ]
        exact toSortedE.apply_symm_apply (toE i)
      exact congrArg Subtype.val hsub
    have hrhs_term : ∀ E' ∈ (Finset.range M).powersetCard N,
        (f.coeff (sortedExp M N E') • detPoly M N E').coeff a =
          if E' = E then ((Equiv.Perm.sign τ : ℤ) : ℂ) * f.coeff (sortedExp M N E) else 0 := by
      intro E' hE'
      rw [AddMonoidAlgebra.coeff_smul]
      change f.coeff (sortedExp M N E') * (detPoly M N E').coeff a = _
      rw [hdet_coeff E' hE']
      by_cases hEE : E' = E
      · subst hEE
        rw [if_pos rfl]
        have hsum_τ : (∑ σ : Equiv.Perm (Fin N),
            if sortedExp M N E ∘ σ = a then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 0) =
            ((Equiv.Perm.sign τ : ℤ) : ℂ) := by
          have : ∀ σ : Equiv.Perm (Fin N),
              (sortedExp M N E ∘ σ = a) ↔ σ = τ := by
            intro σ
            rw [← hτ]
            constructor
            · intro h
              exact Equiv.ext fun i => sortedExp_injective hE' (congrFun h i)
            · intro h; subst h; rfl
          simp_rw [this]
          simp
        rw [hsum_τ, mul_comm]
      · rw [if_neg hEE]
        have hnone : ∀ σ : Equiv.Perm (Fin N), sortedExp M N E' ∘ σ ≠ a := by
          intro σ h
          have himg := congrArg (fun g : Fin N → ZMod M =>
            Finset.univ.image (fun i => (g i).val)) h
          dsimp only [Function.comp_apply] at himg
          rw [sortedExp_perm_image hE' σ] at himg
          exact hEE himg
        simp [hnone]
    rw [Finset.sum_congr rfl hrhs_term, Finset.sum_ite_eq', if_pos hE]
    rw [← hτ, hf τ (sortedExp M N E)]
  · obtain ⟨i, j, hij, haij⟩ : ∃ i j, i ≠ j ∧ a i = a j := by
      unfold Function.Injective at ha
      push Not at ha
      rcases ha with ⟨i, j, haij, hij⟩
      exact ⟨i, j, hij, haij⟩
    have hcomp : a ∘ Equiv.swap i j = a := by
      ext k
      simp only [Function.comp_apply]
      by_cases hki : k = i
      · subst hki; rw [Equiv.swap_apply_left, haij]
      · by_cases hkj : k = j
        · subst hkj; rw [Equiv.swap_apply_right, haij]
        · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
    have hfa := hf (Equiv.swap i j) a
    rw [hcomp, Equiv.Perm.sign_swap hij] at hfa
    have hfa0 : f.coeff a = 0 := by
      have : f.coeff a = - f.coeff a := by simpa using hfa
      have h2 : (2 : ℂ) * f.coeff a = 0 := by linear_combination this
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hrhs0 : ∀ E' ∈ (Finset.range M).powersetCard N,
        (f.coeff (sortedExp M N E') • detPoly M N E').coeff a = 0 := by
      intro E' hE'
      rw [AddMonoidAlgebra.coeff_smul]
      change f.coeff (sortedExp M N E') * (detPoly M N E').coeff a = _
      rw [hdet_coeff E' hE']
      have hnone : ∀ σ : Equiv.Perm (Fin N), sortedExp M N E' ∘ σ ≠ a := by
        intro σ h
        apply ha
        rw [← h]
        exact (sortedExp_injective hE').comp σ.injective
      simp [hnone]
    rw [hfa0, Finset.sum_congr rfl hrhs0, Finset.sum_const_zero]

lemma evalHom_detPoly {M k : ℕ} (hM : 0 < M) (x : Fin k → ZMod M) (A : Finset ℕ) :
    evalHom hM x (detPoly M k A) =
      (Matrix.of fun i j : Fin k => omegaZ M (x i * sortedExp M k A j)).det := by
  unfold detPoly
  rw [map_sum]
  have h1 : ∀ σ : Equiv.Perm (Fin k),
      evalHom hM x (((Equiv.Perm.sign σ : ℤ) : ℂ) •
        AddMonoidAlgebra.single (sortedExp M k A ∘ σ) (1 : ℂ)) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin k, omegaZ M (x i * sortedExp M k A (σ i)) := by
    intro σ
    rw [map_smul, evalHom_single, one_mul, smul_eq_mul]
    rfl
  rw [Finset.sum_congr rfl fun σ _ => h1 σ]
  rw [← Matrix.det_transpose, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [Matrix.transpose_apply]

lemma evalHom_detPoly_comp_perm {M k : ℕ} (hM : 0 < M) (x : Fin k → ZMod M)
    (τ : Equiv.Perm (Fin k)) (A : Finset ℕ) :
    evalHom hM (x ∘ τ) (detPoly M k A) =
      ((Equiv.Perm.sign τ : ℤ) : ℂ) * evalHom hM x (detPoly M k A) := by
  rw [evalHom_detPoly hM, evalHom_detPoly hM]
  have hsub : (Matrix.of fun i j : Fin k => omegaZ M ((x ∘ τ) i * sortedExp M k A j)) =
      (Matrix.of fun i j : Fin k => omegaZ M (x i * sortedExp M k A j)).submatrix τ id := by
    ext i j; rfl
  rw [hsub, Matrix.det_permute]

lemma evalHom_detPoly_not_inj {M k : ℕ} (hM : 0 < M) {x : Fin k → ZMod M}
    (hx : ¬ Function.Injective x) (A : Finset ℕ) :
    evalHom hM x (detPoly M k A) = 0 := by
  obtain ⟨i, j, hij, hxij⟩ : ∃ i j, i ≠ j ∧ x i = x j := by
    unfold Function.Injective at hx
    push Not at hx
    rcases hx with ⟨i, j, hxij, hij⟩
    exact ⟨i, j, hij, hxij⟩
  rw [evalHom_detPoly hM]
  apply Matrix.det_zero_of_row_eq hij
  ext c
  simp [hxij]

end SortedSetsAndDetPoly

section FourierMatrixAndJacobi

noncomputable def U (M : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun i j => (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * omegaZ M ((i : ZMod M) * (j : ZMod M))

noncomputable def Ustar (M : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun j i => (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * omegaZ M (-((i : ZMod M) * (j : ZMod M)))

lemma U_mul_Ustar {M : ℕ} [NeZero M] (hM : 0 < M) : U M * Ustar M = 1 := by
  ext i i'
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsqrt : (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * (((Real.sqrt M)⁻¹ : ℝ) : ℂ) = ((M : ℂ)⁻¹) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg M),
      Complex.ofReal_inv, Complex.ofReal_natCast]
  have hterm : ∀ j : Fin M,
      U M i j * Ustar M j i' = (M : ℂ)⁻¹ * omegaZ M ((j : ZMod M) * ((i : ZMod M) - (i' : ZMod M))) := by
    intro j
    simp only [U, Ustar, Matrix.of_apply]
    push_cast
    calc
      ((Real.sqrt M : ℂ)⁻¹ * omegaZ M ((i : ZMod M) * (j : ZMod M))) *
          ((Real.sqrt M : ℂ)⁻¹ * omegaZ M (-((i' : ZMod M) * (j : ZMod M))))
        = (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * (((Real.sqrt M)⁻¹ : ℝ) : ℂ) *
            (omegaZ M ((i : ZMod M) * (j : ZMod M)) * omegaZ M (-((i' : ZMod M) * (j : ZMod M)))) := by
          push_cast; ring
      _ = (M : ℂ)⁻¹ * omegaZ M ((j : ZMod M) * ((i : ZMod M) - (i' : ZMod M))) := by
          rw [hsqrt, ← omegaZ_add hM]
          congr 2
          ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum : ∑ j : Fin M, omegaZ M ((j : ZMod M) * ((i : ZMod M) - (i' : ZMod M))) =
      ∑ z : ZMod M, omegaZ M (z * ((i : ZMod M) - (i' : ZMod M))) := by
    let finZMod : Fin M ≃ ZMod M :=
      ⟨fun j => (j : ZMod M), fun z => ⟨z.val, ZMod.val_lt z⟩,
        fun j => Fin.ext (ZMod.val_natCast_of_lt j.isLt),
        fun z => ZMod.natCast_zmod_val z⟩
    exact Fintype.sum_equiv finZMod _ _ fun j => rfl
  rw [hsum, sum_omegaZ_mul hM]
  have hcast : ((i : ZMod M) = (i' : ZMod M)) ↔ i = i' := by
    constructor
    · intro h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt i'.isLt] at hv
      exact Fin.ext hv
    · intro h; subst h; rfl
  simp only [sub_eq_zero, hcast]
  split_ifs with hii
  · exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hM.ne')
  · rw [mul_zero]

lemma U_det_ne_zero {M : ℕ} [NeZero M] (hM : 0 < M) : (U M).det ≠ 0 := by
  intro h0
  have h1 := congrArg Matrix.det (U_mul_Ustar hM)
  rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
  exact zero_ne_one h1

def invCount {M : ℕ} (π : Equiv.Perm (Fin M)) : ℕ :=
  (Finset.univ.filter fun p : Fin M × Fin M => p.1 < p.2 ∧ π p.2 < π p.1).card

lemma sign_eq_neg_one_pow_invCount {M : ℕ} (π : Equiv.Perm (Fin M)) :
    ((Equiv.Perm.sign π : ℤ) : ℂ) = (-1 : ℂ) ^ invCount π := by
  suffices hR : ((Equiv.Perm.sign π : ℤ) : ℝ) = (-1 : ℝ) ^ invCount π by
    have hZ : (Equiv.Perm.sign π : ℤ) = (-1 : ℤ) ^ invCount π := by
      exact_mod_cast hR
    exact_mod_cast hZ
  let V : Matrix (Fin M) (Fin M) ℝ := Matrix.vandermonde (fun i : Fin M => (i : ℝ))
  let P : Finset (Fin M × Fin M) := Finset.univ.filter (fun p : Fin M × Fin M => p.1 < p.2)
  have hprod_P : ∀ f : Fin M → Fin M → ℝ,
      (∏ i : Fin M, ∏ j ∈ Finset.Ioi i, f i j) = ∏ p ∈ P, f p.1 p.2 := by
    intro f
    rw [Finset.prod_sigma']
    refine Finset.prod_bij (fun ⟨i, j⟩ _ => (i, j)) ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ hij
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hij
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      cases h; rfl
    · rintro ⟨i, j⟩ hij
      rcases Finset.mem_filter.mp hij with ⟨_, hij'⟩
      exact ⟨⟨i, j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr hij'⟩, rfl⟩
    · rintro ⟨i, j⟩ _; rfl
  have hV_det : V.det = ∏ p ∈ P, ((p.2 : ℝ) - (p.1 : ℝ)) := by
    rw [Matrix.det_vandermonde, hprod_P]
  have hV_pos : 0 < V.det := by
    rw [hV_det]
    refine Finset.prod_pos fun p hp => ?_
    have hp' : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have : (p.1 : ℝ) < (p.2 : ℝ) := Nat.cast_lt.mpr hp'
    linarith
  have hVperm : (V.submatrix π id).det = ((Equiv.Perm.sign π : ℤ) : ℝ) * V.det := by
    rw [Matrix.det_permute]
  have hVperm2 : (V.submatrix π id).det = ∏ p ∈ P, ((π p.2 : ℝ) - (π p.1 : ℝ)) := by
    have hsub : V.submatrix π id = Matrix.vandermonde (fun i : Fin M => (π i : ℝ)) := by
      ext i j; rfl
    rw [hsub, Matrix.det_vandermonde, hprod_P]
  have hsplit : (∏ p ∈ P, ((π p.2 : ℝ) - (π p.1 : ℝ))) =
      (-1 : ℝ) ^ invCount π * ∏ p ∈ P, |(π p.2 : ℝ) - (π p.1 : ℝ)| := by
    have hterm : ∀ p : Fin M × Fin M, ((π p.2 : ℝ) - (π p.1 : ℝ)) =
        (if π p.2 < π p.1 then (-1 : ℝ) else 1) * |(π p.2 : ℝ) - (π p.1 : ℝ)| := by
      intro p
      by_cases h : π p.2 < π p.1
      · have hr : (π p.2 : ℝ) < (π p.1 : ℝ) := Nat.cast_lt.mpr h
        rw [if_pos h, abs_of_neg (sub_neg.mpr hr)]; ring
      · have hr : (π p.1 : ℝ) ≤ (π p.2 : ℝ) := Nat.cast_le.mpr (not_lt.mp h)
        rw [if_neg h, abs_of_nonneg (sub_nonneg.mpr hr), one_mul]
    rw [Finset.prod_congr rfl (fun p _ => hterm p), Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 2
    rw [Finset.filter_filter]
  have habs_eq : (∏ p ∈ P, |(π p.2 : ℝ) - (π p.1 : ℝ)|) = V.det := by
    rw [hV_det]
    refine Finset.prod_bij (fun p _ => if π p.1 < π p.2 then (π p.1, π p.2) else (π p.2, π p.1))
      ?_ ?_ ?_ ?_
    · intro p hp
      have hp' : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hne : π p.1 ≠ π p.2 := fun h => hp'.ne (π.injective h)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      split_ifs with h
      · exact h
      · exact lt_of_le_of_ne (not_lt.mp h) hne.symm
    · intro p₁ hp₁ p₂ hp₂ h
      have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
      have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
      split_ifs at h with c1 c2
      · have e1 : p₁.1 = p₂.1 := π.injective (congrArg Prod.fst h)
        have e2 : p₁.2 = p₂.2 := π.injective (congrArg Prod.snd h)
        exact Prod.ext e1 e2
      · have e1 : p₁.1 = p₂.2 := π.injective (congrArg Prod.fst h)
        have e2 : p₁.2 = p₂.1 := π.injective (congrArg Prod.snd h)
        omega
      · have e1 : p₁.2 = p₂.1 := π.injective (congrArg Prod.fst h)
        have e2 : p₁.1 = p₂.2 := π.injective (congrArg Prod.snd h)
        omega
      · have e1 : p₁.2 = p₂.2 := π.injective (congrArg Prod.fst h)
        have e2 : p₁.1 = p₂.1 := π.injective (congrArg Prod.snd h)
        exact Prod.ext e2 e1
    · intro q hq
      have hq' : q.1 < q.2 := (Finset.mem_filter.mp hq).2
      by_cases hlt : π.symm q.1 < π.symm q.2
      · refine ⟨(π.symm q.1, π.symm q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_⟩
        simp [hq']
      · have hne : π.symm q.2 ≠ π.symm q.1 := fun h => hq'.ne (π.symm.injective h).symm
        have hlt2 : π.symm q.2 < π.symm q.1 := lt_of_le_of_ne (not_lt.mp hlt) hne
        refine ⟨(π.symm q.2, π.symm q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt2⟩, ?_⟩
        have hnot : ¬ q.2 < q.1 := not_lt.mpr hq'.le
        simp [hnot]
    · intro p hp
      split_ifs with h
      · have hr : (π p.1 : ℝ) ≤ (π p.2 : ℝ) := Nat.cast_le.mpr h.le
        rw [abs_of_nonneg (sub_nonneg.mpr hr)]
      · have hr : (π p.2 : ℝ) ≤ (π p.1 : ℝ) := Nat.cast_le.mpr (not_lt.mp h)
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hr)]
  rw [hVperm] at hVperm2
  have hfinal : ((Equiv.Perm.sign π : ℤ) : ℝ) * V.det = (-1 : ℝ) ^ invCount π * V.det := by
    rw [hVperm2, hsplit, habs_eq]
  exact mul_right_cancel₀ hV_pos.ne' hfinal

noncomputable def splitEquiv {M K N : ℕ} (hKM : K + N = M)
    (A : Finset ℕ) (hA : A ∈ (Finset.range M).powersetCard K)
    (B : Finset ℕ) (hB : B ∈ (Finset.range M).powersetCard N)
    (hdisj : Disjoint A B) :
    Fin K ⊕ Fin N ≃ Fin M :=
  Equiv.ofBijective
    (fun s => match s with
      | Sum.inl i => sortedFin M K A hA i
      | Sum.inr j => sortedFin M N B hB j)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro x y hxy
      rcases x with i | j <;> rcases y with i' | j'
      · exact congrArg Sum.inl ((sortedFin_strictMono hA).injective hxy)
      · exfalso
        have hi : (sortedFin M K A hA i : ℕ) ∈ A :=
          (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
        have hj : (sortedFin M N B hB j' : ℕ) ∈ B :=
          (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
        have heq : (sortedFin M K A hA i : ℕ) = (sortedFin M N B hB j' : ℕ) :=
          congrArg Fin.val hxy
        exact Finset.disjoint_left.mp hdisj hi (heq ▸ hj)
      · exfalso
        have hj : (sortedFin M N B hB j : ℕ) ∈ B :=
          (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
        have hi : (sortedFin M K A hA i' : ℕ) ∈ A :=
          (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
        have heq : (sortedFin M N B hB j : ℕ) = (sortedFin M K A hA i' : ℕ) :=
          congrArg Fin.val hxy
        exact Finset.disjoint_left.mp hdisj hi (heq ▸ hj)
      · exact congrArg Sum.inr ((sortedFin_strictMono hB).injective hxy),
      by simp [hKM]⟩)

lemma sdiff_mem_powersetCard {M N K : ℕ} (hKM : K + N = M) {A : Finset ℕ}
    (hA : A ∈ (Finset.range M).powersetCard N) :
    Finset.range M \ A ∈ (Finset.range M).powersetCard K := by
  rcases Finset.mem_powersetCard.mp hA with ⟨hsub, hcard⟩
  refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, ?_⟩
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_range, hcard]
  omega

lemma neg_one_pow_sum {α : Type*} (s : Finset α) (f : α → ℕ) :
    (-1 : ℂ) ^ (∑ a ∈ s, f a) = ∏ a ∈ s, (-1 : ℂ) ^ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, pow_add, ih]

lemma sign_splitPerm_right {M N K : ℕ} (hKM : K + N = M) (E : Finset ℕ)
    (hE : E ∈ (Finset.range M).powersetCard N) :
    let hEc := sdiff_mem_powersetCard hKM hE
    let eR := splitEquiv hKM (Finset.range M \ E) hEc E hE disjoint_sdiff_self_left
    let sumFin : Fin K ⊕ Fin N ≃ Fin M := finSumFinEquiv.trans (finCongr hKM)
    let πR : Equiv.Perm (Fin M) := sumFin.symm.trans eR
    ((Equiv.Perm.sign πR : ℤ) : ℂ) =
      (∏ j : Fin N, (-1 : ℂ) ^ (M - 1) * (-1 : ℂ) ^ (N - 1 - j.val)) *
        (-1 : ℂ) ^ (∑ e ∈ E, e) := by
  intro hEc eR sumFin πR
  rw [sign_eq_neg_one_pow_invCount]
  let P : Finset (Fin M × Fin M) :=
    Finset.univ.filter fun p : Fin M × Fin M => p.1 < p.2 ∧ πR p.2 < πR p.1
  let Q : Finset (Fin K × Fin N) :=
    Finset.univ.filter fun ij =>
      sortedFin M N E hE ij.2 < sortedFin M K (Finset.range M \ E) hEc ij.1
  change (-1 : ℂ) ^ P.card = _
  have hPQ : P.card = Q.card := by
    refine (Finset.card_bij (fun ij _ => (sumFin (Sum.inl ij.1), sumFin (Sum.inr ij.2)))
      ?_ ?_ ?_).symm
    · intro ij hij
      have hij' := (Finset.mem_filter.mp hij).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · change (ij.1 : ℕ) < K + (ij.2 : ℕ)
        exact Nat.lt_of_lt_of_le ij.1.isLt (Nat.le_add_right K ij.2.val)
      · simp only [πR, Equiv.trans_apply, Equiv.symm_apply_apply]
        exact hij'
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      have e1 : sumFin (Sum.inl i₁) = sumFin (Sum.inl i₂) := congrArg Prod.fst h
      have e2 : sumFin (Sum.inr j₁) = sumFin (Sum.inr j₂) := congrArg Prod.snd h
      exact Prod.ext (Sum.inl.inj (sumFin.injective e1)) (Sum.inr.inj (sumFin.injective e2))
    · intro ⟨u, v⟩ huv
      rcases Finset.mem_filter.mp huv with ⟨_, huv_lt, hπ_lt⟩
      cases hu : sumFin.symm u with
      | inl i =>
        cases hv : sumFin.symm v with
        | inl i' =>
          exfalso
          have hu' : u = sumFin (Sum.inl i) := (Equiv.symm_apply_eq sumFin).mp hu
          have hv' : v = sumFin (Sum.inl i') := (Equiv.symm_apply_eq sumFin).mp hv
          rw [hu', hv'] at huv_lt hπ_lt
          simp only [πR, Equiv.trans_apply, Equiv.symm_apply_apply] at hπ_lt
          have hi : i < i' := huv_lt
          have hπ : sortedFin M K (Finset.range M \ E) hEc i' <
              sortedFin M K (Finset.range M \ E) hEc i := hπ_lt
          exact lt_asymm hπ ((sortedFin_strictMono hEc) hi)
        | inr j =>
          refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · have hu' : u = sumFin (Sum.inl i) := (Equiv.symm_apply_eq sumFin).mp hu
            have hv' : v = sumFin (Sum.inr j) := (Equiv.symm_apply_eq sumFin).mp hv
            rw [hu', hv'] at hπ_lt
            simp only [πR, Equiv.trans_apply, Equiv.symm_apply_apply] at hπ_lt
            exact hπ_lt
          · have hu' : u = sumFin (Sum.inl i) := (Equiv.symm_apply_eq sumFin).mp hu
            have hv' : v = sumFin (Sum.inr j) := (Equiv.symm_apply_eq sumFin).mp hv
            exact Prod.ext hu'.symm hv'.symm
      | inr j =>
        exfalso
        have hu' : u = sumFin (Sum.inr j) := (Equiv.symm_apply_eq sumFin).mp hu
        cases hv : sumFin.symm v with
        | inl i =>
          have hv' : v = sumFin (Sum.inl i) := (Equiv.symm_apply_eq sumFin).mp hv
          rw [hu', hv'] at huv_lt
          change K + j.val < i.val at huv_lt
          omega
        | inr j' =>
          have hv' : v = sumFin (Sum.inr j') := (Equiv.symm_apply_eq sumFin).mp hv
          rw [hu', hv'] at huv_lt hπ_lt
          simp only [πR, Equiv.trans_apply, Equiv.symm_apply_apply] at hπ_lt
          have hj : j < j' := by
            change K + j.val < K + j'.val at huv_lt
            exact Fin.mk_lt_mk.mpr (by omega)
          have hπ : sortedFin M N E hE j' < sortedFin M N E hE j := hπ_lt
          exact lt_asymm hπ ((sortedFin_strictMono hE) hj)
  have hQ_sum : Q.card = ∑ j : Fin N,
      ((Finset.univ : Finset (Fin K)).filter fun i =>
        sortedFin M N E hE j < sortedFin M K (Finset.range M \ E) hEc i).card := by
    let proj : Fin K × Fin N → Fin N := Prod.snd
    rw [Finset.card_eq_sum_card_fiberwise (f := proj) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.card_bij (fun ij _ => ij.1) ?_ ?_ ?_
    · intro ij hij
      rcases Finset.mem_filter.mp hij with ⟨hijQ, hproj⟩
      have hijQ' := (Finset.mem_filter.mp hijQ).2
      change ij.2 = j at hproj
      subst hproj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hijQ'⟩
    · intro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ h
      have hj1 : j₁ = j := (Finset.mem_filter.mp h₁).2
      have hj2 : j₂ = j := (Finset.mem_filter.mp h₂).2
      exact Prod.ext h (hj1.trans hj2.symm)
    · intro i hi
      exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩, rfl⟩
  have hcol : ∀ j : Fin N,
      let c := ((Finset.univ : Finset (Fin K)).filter fun i =>
        sortedFin M N E hE j < sortedFin M K (Finset.range M \ E) hEc i).card
      c + (N - 1 - j.val) + (sortedFin M N E hE j : ℕ) = M - 1 := by
    intro j c
    let e := (sortedFin M N E hE j : ℕ)
    let S := Finset.Ioo e M
    have he_lt : e < M := (sortedFin M N E hE j).isLt
    have hS_card : S.card = M - 1 - e := by
      simp only [S, Nat.card_Ioo]
      omega
    have hEc_card : c = (S ∩ (Finset.range M \ E)).card := by
      refine Finset.card_bij (fun i _ => (sortedFin M K (Finset.range M \ E) hEc i : ℕ)) ?_ ?_ ?_
      · intro i hi
        have hi' : sortedFin M N E hE j < sortedFin M K (Finset.range M \ E) hEc i :=
          (Finset.mem_filter.mp hi).2
        refine Finset.mem_inter.mpr ⟨Finset.mem_Ioo.mpr ⟨hi', (sortedFin M K _ hEc i).isLt⟩, ?_⟩
        exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
      · intro i₁ _ i₂ _ h
        exact (sortedFin_strictMono hEc).injective (Fin.ext h)
      · intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxS, hxEc⟩
        have hxS' := Finset.mem_Ioo.mp hxS
        have hx' : x ∈ (Finset.range M \ E).sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hxEc
        obtain ⟨idx, hidx, hval⟩ := List.mem_iff_getElem.mp hx'
        have hcard : idx < K := by
          rwa [Finset.length_sort, (Finset.mem_powersetCard.mp hEc).2] at hidx
        refine ⟨⟨idx, hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hval⟩
        change e < (sortedFin M K (Finset.range M \ E) hEc ⟨idx, hcard⟩ : ℕ)
        change (sortedFin M K (Finset.range M \ E) hEc ⟨idx, hcard⟩ : ℕ) = x at hval
        omega
    have hE_card : (Finset.Ioi j).card = (S ∩ E).card := by
      refine Finset.card_bij (fun j' _ => (sortedFin M N E hE j' : ℕ)) ?_ ?_ ?_
      · intro j' hj'
        have hj_lt : j < j' := Finset.mem_Ioi.mp hj'
        have he_lt' : e < (sortedFin M N E hE j' : ℕ) := (sortedFin_strictMono hE) hj_lt
        refine Finset.mem_inter.mpr ⟨Finset.mem_Ioo.mpr ⟨he_lt', (sortedFin M N E hE j').isLt⟩, ?_⟩
        exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
      · intro j₁ _ j₂ _ h
        exact (sortedFin_strictMono hE).injective (Fin.ext h)
      · intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxS, hxE⟩
        have hxS' := Finset.mem_Ioo.mp hxS
        have hx' : x ∈ E.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hxE
        obtain ⟨idx, hidx, hval⟩ := List.mem_iff_getElem.mp hx'
        have hcard : idx < N := by
          rwa [Finset.length_sort, (Finset.mem_powersetCard.mp hE).2] at hidx
        have hlt : j < ⟨idx, hcard⟩ := by
          by_contra hle
          have hle' : (⟨idx, hcard⟩ : Fin N) ≤ j := not_lt.mp hle
          have hmono := (sortedFin_strictMono hE).monotone hle'
          change (sortedFin M N E hE ⟨idx, hcard⟩ : ℕ) ≤ e at hmono
          change (sortedFin M N E hE ⟨idx, hcard⟩ : ℕ) = x at hval
          omega
        exact ⟨⟨idx, hcard⟩, Finset.mem_Ioi.mpr hlt, hval⟩
    have hIoi_card : (Finset.Ioi j).card = N - 1 - j.val := by
      rw [Fin.card_Ioi]
    have hS_split : S = (S ∩ (Finset.range M \ E)) ∪ (S ∩ E) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_range]
      constructor
      · intro hx
        have hxM : x < M := (Finset.mem_Ioo.mp hx).2
        by_cases hxE : x ∈ E
        · exact Or.inr ⟨hx, hxE⟩
        · exact Or.inl ⟨hx, hxM, hxE⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hS_disj : Disjoint (S ∩ (Finset.range M \ E)) (S ∩ E) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx1).2).2 (Finset.mem_inter.mp hx2).2
    have hsum_card := congrArg Finset.card hS_split
    rw [Finset.card_union_of_disjoint hS_disj, ← hEc_card, ← hE_card, hIoi_card, hS_card] at hsum_card
    omega
  rw [hPQ, hQ_sum]
  have hpow_sum : (-1 : ℂ) ^ ∑ j : Fin N,
        ((Finset.univ : Finset (Fin K)).filter fun i =>
          sortedFin M N E hE j < sortedFin M K (Finset.range M \ E) hEc i).card =
      ∏ j : Fin N, (-1 : ℂ) ^ ((Finset.univ : Finset (Fin K)).filter fun i =>
        sortedFin M N E hE j < sortedFin M K (Finset.range M \ E) hEc i).card :=
    neg_one_pow_sum Finset.univ _
  rw [hpow_sum]
  have hterm : ∀ j : Fin N,
      (-1 : ℂ) ^ ((Finset.univ : Finset (Fin K)).filter fun i =>
        sortedFin M N E hE j < sortedFin M K (Finset.range M \ E) hEc i).card =
      ((-1 : ℂ) ^ (M - 1) * (-1 : ℂ) ^ (N - 1 - j.val)) *
        (-1 : ℂ) ^ (sortedFin M N E hE j : ℕ) := by
    intro j
    have hc := hcol j
    have hpow : (-1 : ℂ) ^ (((Finset.univ : Finset (Fin K)).filter fun i =>
          sortedFin M N E hE j < sortedFin M K (Finset.range M \ E) hEc i).card +
        (N - 1 - j.val) + (sortedFin M N E hE j : ℕ)) = (-1 : ℂ) ^ (M - 1) := by
      rw [hc]
    rw [pow_add, pow_add] at hpow
    have hsq1 : (-1 : ℂ) ^ (N - 1 - j.val) * (-1 : ℂ) ^ (N - 1 - j.val) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hsq2 : (-1 : ℂ) ^ (sortedFin M N E hE j : ℕ) *
        (-1 : ℂ) ^ (sortedFin M N E hE j : ℕ) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc
      (-1 : ℂ) ^ ((Finset.univ : Finset (Fin K)).filter fun i =>
          sortedFin M N E hE j < sortedFin M K (Finset.range M \ E) hEc i).card
        = (-1 : ℂ) ^ ((Finset.univ : Finset (Fin K)).filter fun i =>
            sortedFin M N E hE j < sortedFin M K (Finset.range M \ E) hEc i).card *
          1 * 1 := by ring
      _ = (-1 : ℂ) ^ ((Finset.univ : Finset (Fin K)).filter fun i =>
            sortedFin M N E hE j < sortedFin M K (Finset.range M \ E) hEc i).card *
          ((-1 : ℂ) ^ (N - 1 - j.val) * (-1 : ℂ) ^ (N - 1 - j.val)) *
          ((-1 : ℂ) ^ (sortedFin M N E hE j : ℕ) * (-1 : ℂ) ^ (sortedFin M N E hE j : ℕ)) := by
            rw [hsq1, hsq2]
      _ = ((-1 : ℂ) ^ ((Finset.univ : Finset (Fin K)).filter fun i =>
            sortedFin M N E hE j < sortedFin M K (Finset.range M \ E) hEc i).card *
          (-1 : ℂ) ^ (N - 1 - j.val) * (-1 : ℂ) ^ (sortedFin M N E hE j : ℕ)) *
          (-1 : ℂ) ^ (N - 1 - j.val) * (-1 : ℂ) ^ (sortedFin M N E hE j : ℕ) := by ring
      _ = (-1 : ℂ) ^ (M - 1) * (-1 : ℂ) ^ (N - 1 - j.val) *
          (-1 : ℂ) ^ (sortedFin M N E hE j : ℕ) := by rw [hpow]
      _ = ((-1 : ℂ) ^ (M - 1) * (-1 : ℂ) ^ (N - 1 - j.val)) *
          (-1 : ℂ) ^ (sortedFin M N E hE j : ℕ) := by ring
  simp_rw [hterm, Finset.prod_mul_distrib, ← neg_one_pow_sum Finset.univ _, sum_sortedFin_eq hE]

lemma jacobi_minor {M N K : ℕ} [NeZero M] (hM : 0 < M) (hKM : K + N = M)
    (Y : Finset ℕ) (hY : Y ∈ (Finset.range M).powersetCard K)
    (E : Finset ℕ) (hE : E ∈ (Finset.range M).powersetCard N) :
    let Yc := Finset.range M \ Y
    let Ec := Finset.range M \ E
    let hYc := sdiff_mem_powersetCard (by omega : N + K = M) hY
    let hEc := sdiff_mem_powersetCard hKM hE
    let sumFin : Fin K ⊕ Fin N ≃ Fin M := finSumFinEquiv.trans (finCongr hKM)
    let πL : Equiv.Perm (Fin M) :=
      sumFin.symm.trans (splitEquiv hKM Y hY Yc hYc disjoint_sdiff_self_right)
    let πR : Equiv.Perm (Fin M) :=
      sumFin.symm.trans (splitEquiv hKM Ec hEc E hE disjoint_sdiff_self_left)
    evalHom hM (sortedExp M K Y) (detPoly M K Ec) =
      ((Real.sqrt M : ℂ) ^ K * ((Real.sqrt M : ℂ)⁻¹) ^ N * (U M).det *
        ((Equiv.Perm.sign πL : ℤ) : ℂ) * ((Equiv.Perm.sign πR : ℤ) : ℂ)) *
      evalHom hM (fun i => -sortedExp M N Yc i) (detPoly M N E) := by
  intro Yc Ec hYc hEc sumFin πL πR
  let eL := splitEquiv hKM Y hY Yc hYc disjoint_sdiff_self_right
  let eR := splitEquiv hKM Ec hEc E hE disjoint_sdiff_self_left
  let Ublk : Matrix (Fin K ⊕ Fin N) (Fin K ⊕ Fin N) ℂ := (U M).submatrix eL eR
  let Ustarblk : Matrix (Fin K ⊕ Fin N) (Fin K ⊕ Fin N) ℂ := (Ustar M).submatrix eR eL
  have hprod_blk : Ublk * Ustarblk = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Ublk, Ustarblk, Matrix.submatrix_apply]
    have heR : ∑ c : Fin K ⊕ Fin N, U M (eL a) (eR c) * Ustar M (eR c) (eL b) =
        ∑ k : Fin M, U M (eL a) k * Ustar M k (eL b) :=
      Fintype.sum_equiv eR _ _ fun c => rfl
    rw [heR, ← Matrix.mul_apply, U_mul_Ustar hM, Matrix.one_apply]
    simp [eL.injective.eq_iff]
  let B : Matrix (Fin K ⊕ Fin N) (Fin K ⊕ Fin N) ℂ :=
    Matrix.fromBlocks 1 Ustarblk.toBlocks₁₂ 0 Ustarblk.toBlocks₂₂
  have hUblk_eq : Ublk = Matrix.fromBlocks Ublk.toBlocks₁₁ Ublk.toBlocks₁₂
      Ublk.toBlocks₂₁ Ublk.toBlocks₂₂ := (Matrix.fromBlocks_toBlocks Ublk).symm
  have hUstarblk_eq : Ustarblk = Matrix.fromBlocks Ustarblk.toBlocks₁₁ Ustarblk.toBlocks₁₂
      Ustarblk.toBlocks₂₁ Ustarblk.toBlocks₂₂ := (Matrix.fromBlocks_toBlocks Ustarblk).symm
  have hmulB : Ublk * B = Matrix.fromBlocks Ublk.toBlocks₁₁ 0 Ublk.toBlocks₂₁ 1 := by
    conv_lhs => rw [hUblk_eq]
    rw [Matrix.fromBlocks_multiply]
    have h12 : Ublk.toBlocks₁₁ * Ustarblk.toBlocks₁₂ + Ublk.toBlocks₁₂ * Ustarblk.toBlocks₂₂ = 0 := by
      ext i j
      have h := congrFun (congrFun hprod_blk (Sum.inl i)) (Sum.inr j)
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
        Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₂] using h
    have h22 : Ublk.toBlocks₂₁ * Ustarblk.toBlocks₁₂ + Ublk.toBlocks₂₂ * Ustarblk.toBlocks₂₂ = 1 := by
      ext i j
      have h := congrFun (congrFun hprod_blk (Sum.inr i)) (Sum.inr j)
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
        Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₂] using h
    simp [h12, h22]
  have hdet_mul := congrArg Matrix.det hmulB
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, Matrix.det_one, one_mul, mul_one] at hdet_mul
  have hUblk_det : Ublk.det =
      ((Equiv.Perm.sign πL : ℤ) : ℂ) * ((Equiv.Perm.sign πR : ℤ) : ℂ) * (U M).det := by
    have hsub : Ublk = ((U M).submatrix πL πR).submatrix sumFin sumFin := by
      ext a b
      dsimp [Ublk, eL, eR, πL, πR]
      simp
    rw [hsub, Matrix.det_submatrix_equiv_self]
    have hsub2 : ((U M).submatrix πL πR).det =
        ((Equiv.Perm.sign πL : ℤ) : ℂ) * ((Equiv.Perm.sign πR : ℤ) : ℂ) * (U M).det := by
      have hrow : ((U M).submatrix πL πR) = ((U M).submatrix id πR).submatrix πL id := by
        ext i j; rfl
      rw [hrow, Matrix.det_permute]
      have hcol : ((U M).submatrix id πR).det = ((Equiv.Perm.sign πR : ℤ) : ℂ) * (U M).det := by
        rw [← Matrix.det_transpose]
        have ht : Matrix.transpose ((U M).submatrix id πR) = (Matrix.transpose (U M)).submatrix πR id := by
          ext i j; rfl
        rw [ht, Matrix.det_permute, Matrix.det_transpose]
      rw [hcol]
      simp [mul_assoc]
    exact hsub2
  have h11_det : Ublk.toBlocks₁₁.det =
      ((Real.sqrt M : ℂ)⁻¹) ^ K * evalHom hM (sortedExp M K Y) (detPoly M K Ec) := by
    have hmat : Ublk.toBlocks₁₁ =
        ((Real.sqrt M : ℂ)⁻¹) • Matrix.of (fun i j : Fin K =>
          omegaZ M (sortedExp M K Y i * sortedExp M K Ec j)) := by
      ext i j
      simp only [Matrix.toBlocks₁₁, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, Ublk, U, eL, eR, splitEquiv, Equiv.ofBijective_apply]
      rw [sortedExp_eq_val hY, sortedExp_eq_val hEc]
      push_cast
      rfl
    rw [hmat, Matrix.det_smul, Fintype.card_fin, evalHom_detPoly hM]
  have h22_det : Ustarblk.toBlocks₂₂.det =
      ((Real.sqrt M : ℂ)⁻¹) ^ N *
        evalHom hM (fun i => -sortedExp M N Yc i) (detPoly M N E) := by
    have hmat : Ustarblk.toBlocks₂₂ =
        ((Real.sqrt M : ℂ)⁻¹) • Matrix.transpose (Matrix.of (fun i j : Fin N =>
          omegaZ M ((-sortedExp M N Yc i) * sortedExp M N E j))) := by
      ext j i
      simp only [Matrix.toBlocks₂₂, Matrix.submatrix_apply, Matrix.smul_apply,
        Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul, Ustarblk, Ustar, eR, eL,
        splitEquiv, Equiv.ofBijective_apply]
      rw [sortedExp_eq_val hYc, sortedExp_eq_val hE]
      push_cast
      congr 2
      ring
    rw [hmat, Matrix.det_smul, Fintype.card_fin, Matrix.det_transpose, evalHom_detPoly hM]
  rw [hUblk_det, h11_det, h22_det] at hdet_mul
  have hsqrt_ne : ((Real.sqrt M : ℂ) ^ K) ≠ 0 := by
    apply pow_ne_zero
    rw [Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM)).ne'
  have hsqrt_inv : (Real.sqrt M : ℂ) ^ K * ((Real.sqrt M : ℂ)⁻¹) ^ K = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (by
      rw [Complex.ofReal_ne_zero]
      exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM)).ne'), one_pow]
  calc
    evalHom hM (sortedExp M K Y) (detPoly M K Ec)
      = ((Real.sqrt M : ℂ) ^ K * ((Real.sqrt M : ℂ)⁻¹) ^ K) *
          evalHom hM (sortedExp M K Y) (detPoly M K Ec) := by rw [hsqrt_inv, one_mul]
    _ = (Real.sqrt M : ℂ) ^ K * (((Real.sqrt M : ℂ)⁻¹) ^ K *
          evalHom hM (sortedExp M K Y) (detPoly M K Ec)) := by ring
    _ = (Real.sqrt M : ℂ) ^ K *
          ((((Equiv.Perm.sign πL : ℤ) : ℂ) * ((Equiv.Perm.sign πR : ℤ) : ℂ) * (U M).det) *
            (((Real.sqrt M : ℂ)⁻¹) ^ N *
              evalHom hM (fun i => -sortedExp M N Yc i) (detPoly M N E))) := by
          rw [← hdet_mul]
    _ = ((Real.sqrt M : ℂ) ^ K * ((Real.sqrt M : ℂ)⁻¹) ^ N * (U M).det *
          ((Equiv.Perm.sign πL : ℤ) : ℂ) * ((Equiv.Perm.sign πR : ℤ) : ℂ)) *
          evalHom hM (fun i => -sortedExp M N Yc i) (detPoly M N E) := by ring

end FourierMatrixAndJacobi

section MainTheorem

theorem main_proof :
    ∀ M N : ℕ, 1 ≤ N → N < M →
      ∃ s : Finset ℕ → ℂ, (∀ E, s E ≠ 0) ∧
        ∀ f g h : R M N, Antisym M N f → Antisym M N g → Antisym M N h →
          phi M N s (f * g * h) = phi M N s f * phi M N s g * phi M N s h := by
  intro M N hN hNM
  have hM : 0 < M := lt_of_lt_of_le hN hNM.le
  have : NeZero M := ⟨hM.ne'⟩
  let K : ℕ := M - N
  have hKM : K + N = M := Nat.sub_add_cancel hNM.le
  let cMN : ℂ := ∏ j : Fin N, (-1 : ℂ) ^ (M - 1) * (-1 : ℂ) ^ (N - 1 - j.val)
  let baseConst : ℂ := (Real.sqrt M : ℂ) ^ K * ((Real.sqrt M : ℂ)⁻¹) ^ N * (U M).det * cMN
  have hbase_ne : baseConst ≠ 0 := by
    have h1 : (Real.sqrt M : ℂ) ^ K ≠ 0 := pow_ne_zero K (by
      rw [Complex.ofReal_ne_zero]
      exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM)).ne')
    have h2 : ((Real.sqrt M : ℂ)⁻¹) ^ N ≠ 0 := pow_ne_zero N (inv_ne_zero (by
      rw [Complex.ofReal_ne_zero]
      exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM)).ne'))
    have h3 : (U M).det ≠ 0 := U_det_ne_zero hM
    have h4 : cMN ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ =>
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4
  let C : ℂ := baseConst⁻¹
  have hC_ne : C ≠ 0 := inv_ne_zero hbase_ne
  let s : Finset ℕ → ℂ := fun E => C * (-1 : ℂ) ^ (∑ e ∈ E, e)
  refine ⟨s, fun E => mul_ne_zero hC_ne (pow_ne_zero _ (by norm_num)), ?_⟩
  have hphi_eval : ∀ (y : Fin K → ZMod M), Function.Injective y →
      ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∃ y' : Fin N → ZMod M,
        ∀ f : R M N, Antisym M N f →
          evalHom hM y (phi M N s f) = ε * evalHom hM y' f := by
    intro y hy
    have : NeZero M := ⟨hM.ne'⟩
    let Y : Finset ℕ := Finset.univ.image (fun i => (y i).val)
    have hY_sub : Y ⊆ Finset.range M := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact Finset.mem_range.mpr (ZMod.val_lt (y i))
    have hy_val_inj : Function.Injective (fun i : Fin K => (y i).val) :=
      fun i j h => hy (ZMod.val_injective M h)
    have hY_card : Y.card = K := by
      rw [Finset.card_image_of_injective _ hy_val_inj, Finset.card_fin]
    have hY : Y ∈ (Finset.range M).powersetCard K :=
      Finset.mem_powersetCard.mpr ⟨hY_sub, hY_card⟩
    let toY : Fin K ≃ ↥Y := Equiv.ofBijective
      (fun i => ⟨(y i).val, Finset.mem_image_of_mem (fun i : Fin K => (y i).val) (Finset.mem_univ i)⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun i j h => hy_val_inj (congrArg Subtype.val h), by simp [hY_card]⟩)
    have hsorted_mem : ∀ i : Fin K, (sortedExp M K Y i).val ∈ Y := fun i => by
      have h := Finset.mem_image_of_mem (fun j : Fin K => (sortedExp M K Y j).val) (Finset.mem_univ i)
      rwa [sortedExp_image hY] at h
    let toSortedY : Fin K ≃ ↥Y := Equiv.ofBijective
      (fun i => ⟨(sortedExp M K Y i).val, hsorted_mem i⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun i j h => sortedExp_injective hY (ZMod.val_injective M (congrArg Subtype.val h)),
          by simp [hY_card]⟩)
    let τ : Equiv.Perm (Fin K) := toY.trans toSortedY.symm
    have hτ : sortedExp M K Y ∘ τ = y := by
      ext i
      apply ZMod.val_injective M
      have hsub : toSortedY (τ i) = toY i := by
        dsimp [τ]
        exact toSortedY.apply_symm_apply (toY i)
      exact congrArg Subtype.val hsub
    let Yc := Finset.range M \ Y
    have hYc := sdiff_mem_powersetCard (by omega : N + K = M) hY
    let sumFin : Fin K ⊕ Fin N ≃ Fin M := finSumFinEquiv.trans (finCongr hKM)
    let πL : Equiv.Perm (Fin M) :=
      sumFin.symm.trans (splitEquiv hKM Y hY Yc hYc disjoint_sdiff_self_right)
    let ε : ℂ := ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign πL : ℤ) : ℂ)
    have hε : ε ^ 2 = 1 := by
      have h1 : (((Equiv.Perm.sign τ : ℤ) : ℂ)) ^ 2 = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
      have h2 : (((Equiv.Perm.sign πL : ℤ) : ℂ)) ^ 2 = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign πL) with h | h <;> simp [h]
      dsimp [ε]
      rw [mul_pow, h1, h2, one_mul]
    refine ⟨ε, hε, fun i => -sortedExp M N Yc i, ?_⟩
    intro f hf
    unfold phi
    rw [map_sum]
    have hterm : ∀ E ∈ (Finset.range M).powersetCard N,
        evalHom hM y ((s E * f.coeff (sortedExp M N E)) •
          detPoly M K (Finset.range M \ E)) =
        ε * evalHom hM (fun i => -sortedExp M N Yc i)
          ((f.coeff (sortedExp M N E)) • detPoly M N E) := by
      intro E hE
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hτ, evalHom_detPoly_comp_perm hM]
      rw [jacobi_minor hM hKM Y hY E hE]
      rw [sign_splitPerm_right hKM E hE]
      have hCcancel : s E * ((Real.sqrt M : ℂ) ^ K * ((Real.sqrt M : ℂ)⁻¹) ^ N * (U M).det *
          ((Equiv.Perm.sign πL : ℤ) : ℂ) *
          (cMN * (-1 : ℂ) ^ (∑ e ∈ E, e))) =
          ((Equiv.Perm.sign πL : ℤ) : ℂ) := by
        dsimp [s, C]
        have hsq : (-1 : ℂ) ^ (∑ e ∈ E, e) * (-1 : ℂ) ^ (∑ e ∈ E, e) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc
          (baseConst⁻¹ * (-1 : ℂ) ^ (∑ e ∈ E, e)) *
              ((Real.sqrt M : ℂ) ^ K * ((Real.sqrt M : ℂ)⁻¹) ^ N * (U M).det *
                ((Equiv.Perm.sign πL : ℤ) : ℂ) * (cMN * (-1 : ℂ) ^ (∑ e ∈ E, e)))
            = (baseConst⁻¹ * baseConst) *
                ((-1 : ℂ) ^ (∑ e ∈ E, e) * (-1 : ℂ) ^ (∑ e ∈ E, e)) *
                ((Equiv.Perm.sign πL : ℤ) : ℂ) := by
                  dsimp [baseConst]; ring
          _ = (1 * 1) * ((Equiv.Perm.sign πL : ℤ) : ℂ) := by
                rw [inv_mul_cancel₀ hbase_ne, hsq]
          _ = ((Equiv.Perm.sign πL : ℤ) : ℂ) := by ring
      calc
        (s E * f.coeff (sortedExp M N E)) * (((Equiv.Perm.sign τ : ℤ) : ℂ) *
            (((Real.sqrt M : ℂ) ^ K * ((Real.sqrt M : ℂ)⁻¹) ^ N * (U M).det *
              ((Equiv.Perm.sign πL : ℤ) : ℂ) * (cMN * (-1 : ℂ) ^ (∑ e ∈ E, e))) *
              evalHom hM (fun i => -sortedExp M N Yc i) (detPoly M N E)))
          = (s E * ((Real.sqrt M : ℂ) ^ K * ((Real.sqrt M : ℂ)⁻¹) ^ N * (U M).det *
              ((Equiv.Perm.sign πL : ℤ) : ℂ) * (cMN * (-1 : ℂ) ^ (∑ e ∈ E, e)))) *
              ((Equiv.Perm.sign τ : ℤ) : ℂ) * f.coeff (sortedExp M N E) *
              evalHom hM (fun i => -sortedExp M N Yc i) (detPoly M N E) := by ring
        _ = ((Equiv.Perm.sign πL : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
              f.coeff (sortedExp M N E) *
              evalHom hM (fun i => -sortedExp M N Yc i) (detPoly M N E) := by
                rw [hCcancel]
        _ = ε * (f.coeff (sortedExp M N E) *
              evalHom hM (fun i => -sortedExp M N Yc i) (detPoly M N E)) := by
                dsimp [ε]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← map_sum,
      ← antisym_eq_sum_detPoly hM f hf]
  intro f g h hf hg hh
  apply evalHom_injective (k := K) hM
  ext y
  simp only [map_mul]
  by_cases hy : Function.Injective y
  · rcases hphi_eval y hy with ⟨ε, hε, y', hy'⟩
    rw [hy' (f * g * h) (antisym_mul_three hM hf hg hh), hy' f hf, hy' g hg, hy' h hh]
    simp only [map_mul]
    calc
      ε * (evalHom hM y' f * evalHom hM y' g * evalHom hM y' h)
        = (ε * 1) * (evalHom hM y' f * evalHom hM y' g * evalHom hM y' h) := by rw [mul_one]
      _ = (ε * ε ^ 2) * (evalHom hM y' f * evalHom hM y' g * evalHom hM y' h) := by rw [hε]
      _ = (ε * evalHom hM y' f) * (ε * evalHom hM y' g) * (ε * evalHom hM y' h) := by ring
  · have hzero : ∀ φ : R M N, evalHom hM y (phi M N s φ) = 0 := by
      intro φ
      unfold phi
      rw [map_sum]
      have h0 : ∀ E ∈ (Finset.range M).powersetCard N,
          evalHom hM y ((s E * φ.coeff (sortedExp M N E)) •
            detPoly M K (Finset.range M \ E)) = 0 := by
        intro E _
        rw [map_smul, evalHom_detPoly_not_inj hM hy, smul_zero]
      rw [Finset.sum_congr rfl h0, Finset.sum_const_zero]
    rw [hzero (f * g * h), hzero f, hzero g, hzero h, zero_mul, zero_mul]

end MainTheorem

end OMA.S_mo_55007_Proof

theorem OMA.solution : type_of% @OMA.S_mo_55007.main :=
  OMA.S_mo_55007_Proof.main_proof

