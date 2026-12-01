import OMAStatements.S_mo_297860

namespace OMA_mo_297860

open Filter
open scoped Topology

abbrev E : Type := lp (fun _ : ℕ => ℝ) 1

abbrev A0 : Type := lp (fun _ : ℕ × ℕ => ℝ) 1

structure A : Type where
  toLp : A0

lemma A.ext {a b : A} (h : a.toLp = b.toLp) : a = b := by
  cases a; cases b; congr

noncomputable def w (j : ℕ) : ℝ := (j + 1 : ℝ)⁻¹

lemma w_nonneg (j : ℕ) : 0 ≤ w j := by unfold w; positivity

lemma w_le_one (j : ℕ) : w j ≤ 1 := by
  unfold w
  rw [inv_le_one₀ (by positivity)]
  linarith

lemma lp1_summable_norm {α : Type*} (f : lp (fun _ : α => ℝ) 1) :
    Summable (fun i => ‖f i‖) := by
  simpa using (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)

lemma lp1_norm_eq {α : Type*} (f : lp (fun _ : α => ℝ) 1) :
    ‖f‖ = ∑' i, ‖f i‖ := by
  simpa using lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal) f

lemma tsum_mul_tsum_nonneg {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (_hf : Summable f) (hg : Summable g)
    (hfg : Summable (fun q : α × β => f q.1 * g q.2)) :
    ∑' q : α × β, f q.1 * g q.2 = (∑' a, f a) * (∑' b, g b) := by
  have hfib := hfg.hasSum.prod_fiberwise fun a => (hg.mul_left (f a)).hasSum
  rw [← hfib.tsum_eq]
  simp_rw [tsum_mul_left]
  exact tsum_mul_right

lemma summable_mul_matrix_aux (f g : ℕ × ℕ → ℝ)
    (hf : Summable (fun p => ‖f p‖)) (hg : Summable (fun p => ‖g p‖)) :
    Summable (fun p : (ℕ × ℕ) × ℕ => ‖f (p.1.1, p.2) * g (p.2, p.1.2) * w p.2‖) := by
  let φ : (ℕ × ℕ) × ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun p => ((p.1.1, p.2), (p.2, p.1.2))
  have hφ : Function.Injective φ := by
    rintro ⟨⟨i₁, k₁⟩, j₁⟩ ⟨⟨i₂, k₂⟩, j₂⟩ h
    simp only [φ, Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl⟩, ⟨_, rfl⟩⟩
    rfl
  have hprod : Summable (fun q : (ℕ × ℕ) × (ℕ × ℕ) => ‖f q.1‖ * ‖g q.2‖) :=
    hf.mul_of_nonneg hg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hcomp := hprod.comp_injective hφ
  refine hcomp.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
  dsimp only [Function.comp_def, φ]
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (w_nonneg p.2)]
  exact mul_le_of_le_one_right (by positivity) (w_le_one p.2)

lemma summable_mul_row_aux (f g : ℕ × ℕ → ℝ)
    (hf : Summable (fun p => ‖f p‖)) (hg : Summable (fun p => ‖g p‖)) (ik : ℕ × ℕ) :
    Summable (fun j => f (ik.1, j) * g (j, ik.2) * w j) := by
  have h : Summable (fun j => ‖f (ik.1, j) * g (j, ik.2) * w j‖) :=
    (summable_mul_matrix_aux f g hf hg).comp_injective (i := fun j => (ik, j))
      (fun j₁ j₂ hj => (Prod.mk.inj hj).2)
  exact Summable.of_norm h

lemma norm_mul_aux (f g : ℕ × ℕ → ℝ)
    (hf : Summable (fun p => ‖f p‖)) (hg : Summable (fun p => ‖g p‖)) :
    Summable (fun ik : ℕ × ℕ => ‖∑' j, f (ik.1, j) * g (j, ik.2) * w j‖) ∧
      ∑' ik : ℕ × ℕ, ‖∑' j, f (ik.1, j) * g (j, ik.2) * w j‖ ≤
        (∑' p, ‖f p‖) * (∑' p, ‖g p‖) := by
  let φ : (ℕ × ℕ) × ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun p => ((p.1.1, p.2), (p.2, p.1.2))
  have hφ : Function.Injective φ := by
    rintro ⟨⟨i₁, k₁⟩, j₁⟩ ⟨⟨i₂, k₂⟩, j₂⟩ h
    simp only [φ, Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl⟩, ⟨_, rfl⟩⟩
    rfl
  have hmat := summable_mul_matrix_aux f g hf hg
  have hrow : ∀ ik : ℕ × ℕ, Summable (fun j => ‖f (ik.1, j) * g (j, ik.2) * w j‖) :=
    fun ik => (summable_mul_row_aux f g hf hg ik).norm
  have hfib := hmat.hasSum.prod_fiberwise fun ik : ℕ × ℕ => (hrow ik).hasSum
  have hsum_ik : Summable (fun ik : ℕ × ℕ => ∑' j : ℕ, ‖f (ik.1, j) * g (j, ik.2) * w j‖) :=
    hfib.summable
  have hmem : Summable (fun ik : ℕ × ℕ => ‖∑' j, f (ik.1, j) * g (j, ik.2) * w j‖) :=
    hsum_ik.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ik => norm_tsum_le_tsum_norm (hrow ik))
  refine ⟨hmem, ?_⟩
  have hprod : Summable (fun q : (ℕ × ℕ) × (ℕ × ℕ) => ‖f q.1‖ * ‖g q.2‖) :=
    hf.mul_of_nonneg hg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have htsum_prod : ∑' q : (ℕ × ℕ) × (ℕ × ℕ), ‖f q.1‖ * ‖g q.2‖ =
      (∑' p, ‖f p‖) * (∑' p, ‖g p‖) :=
    tsum_mul_tsum_nonneg hf hg hprod
  have hcomp := hprod.comp_injective hφ
  have hle_ik : ∀ ik : ℕ × ℕ,
      ‖∑' j, f (ik.1, j) * g (j, ik.2) * w j‖ ≤ ∑' j : ℕ, ‖f (ik.1, j) * g (j, ik.2) * w j‖ :=
    fun ik => norm_tsum_le_tsum_norm (hrow ik)
  have hle_p : ∀ p : (ℕ × ℕ) × ℕ,
      ‖f (p.1.1, p.2) * g (p.2, p.1.2) * w p.2‖ ≤
        ((fun q : (ℕ × ℕ) × (ℕ × ℕ) => ‖f q.1‖ * ‖g q.2‖) ∘ φ) p :=
    fun p => by
      dsimp only [Function.comp_def, φ]
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (w_nonneg p.2)]
      exact mul_le_of_le_one_right (by positivity) (w_le_one p.2)
  calc ∑' ik : ℕ × ℕ, ‖∑' j, f (ik.1, j) * g (j, ik.2) * w j‖
      ≤ ∑' ik : ℕ × ℕ, ∑' j : ℕ, ‖f (ik.1, j) * g (j, ik.2) * w j‖ :=
        Summable.tsum_le_tsum hle_ik hmem hsum_ik
    _ = ∑' p : (ℕ × ℕ) × ℕ, ‖f (p.1.1, p.2) * g (p.2, p.1.2) * w p.2‖ := hfib.tsum_eq
    _ ≤ ∑' p : (ℕ × ℕ) × ℕ, ‖f (p.1.1, p.2)‖ * ‖g (p.2, p.1.2)‖ :=
        Summable.tsum_le_tsum hle_p hmat hcomp
    _ ≤ ∑' q : (ℕ × ℕ) × (ℕ × ℕ), ‖f q.1‖ * ‖g q.2‖ :=
        Summable.tsum_le_tsum_of_inj φ hφ (fun _ _ => by positivity) (fun _ => le_rfl) hcomp hprod
    _ = (∑' p, ‖f p‖) * (∑' p, ‖g p‖) := htsum_prod

noncomputable def mulFun (a b : A) (ik : ℕ × ℕ) : ℝ :=
  ∑' j, a.toLp (ik.1, j) * b.toLp (j, ik.2) * w j

lemma summable_mul_row (a b : A) (ik : ℕ × ℕ) :
    Summable (fun j => a.toLp (ik.1, j) * b.toLp (j, ik.2) * w j) :=
  summable_mul_row_aux a.toLp b.toLp (lp1_summable_norm a.toLp) (lp1_summable_norm b.toLp) ik

lemma memℓp_mul (a b : A) : Memℓp (mulFun a b) 1 := by
  apply memℓp_gen
  simp only [ENNReal.toReal_one, Real.rpow_one]
  exact (norm_mul_aux a.toLp b.toLp (lp1_summable_norm a.toLp) (lp1_summable_norm b.toLp)).1

noncomputable def mulA (a b : A) : A := ⟨⟨mulFun a b, memℓp_mul a b⟩⟩

lemma norm_mulA_le (a b : A) : ‖(mulA a b).toLp‖ ≤ ‖a.toLp‖ * ‖b.toLp‖ := by
  rw [lp1_norm_eq, lp1_norm_eq, lp1_norm_eq]
  exact (norm_mul_aux a.toLp b.toLp (lp1_summable_norm a.toLp) (lp1_summable_norm b.toLp)).2

lemma summable_triple_aux (f g h : ℕ × ℕ → ℝ)
    (hf : Summable (fun p => ‖f p‖)) (hg : Summable (fun p => ‖g p‖))
    (hh : Summable (fun p => ‖h p‖)) (i l : ℕ) :
    Summable (fun p : ℕ × ℕ => f (i, p.1) * g (p.1, p.2) * h (p.2, l) * w p.1 * w p.2) := by
  let φ : ℕ × ℕ → (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) := fun p => ((i, p.1), ((p.1, p.2), (p.2, l)))
  have hφ : Function.Injective φ := by
    rintro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ h'
    simp only [φ, Prod.mk.injEq] at h'
    rcases h' with ⟨⟨_, rfl⟩, ⟨⟨_, rfl⟩, _⟩⟩
    rfl
  have hgh : Summable (fun q : (ℕ × ℕ) × (ℕ × ℕ) => ‖g q.1‖ * ‖h q.2‖) :=
    hg.mul_of_nonneg hh (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hfgh : Summable (fun q : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) =>
      ‖f q.1‖ * (‖g q.2.1‖ * ‖h q.2.2‖)) :=
    hf.mul_of_nonneg hgh (fun _ => norm_nonneg _) (fun _ => by positivity)
  have hcomp := hfgh.comp_injective hφ
  refine Summable.of_norm (hcomp.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_))
  rw [norm_mul, norm_mul, norm_mul, norm_mul,
    Real.norm_of_nonneg (w_nonneg p.1), Real.norm_of_nonneg (w_nonneg p.2)]
  calc ‖f (i, p.1)‖ * ‖g (p.1, p.2)‖ * ‖h (p.2, l)‖ * w p.1 * w p.2
      ≤ ‖f (i, p.1)‖ * ‖g (p.1, p.2)‖ * ‖h (p.2, l)‖ * w p.1 :=
        mul_le_of_le_one_right (mul_nonneg (by positivity) (w_nonneg p.1)) (w_le_one p.2)
    _ ≤ ‖f (i, p.1)‖ * ‖g (p.1, p.2)‖ * ‖h (p.2, l)‖ :=
        mul_le_of_le_one_right (by positivity) (w_le_one p.1)
    _ = ‖f (i, p.1)‖ * (‖g (p.1, p.2)‖ * ‖h (p.2, l)‖) := by ring

lemma mulA_assoc (a b c : A) : mulA (mulA a b) c = mulA a (mulA b c) := by
  apply A.ext
  ext ⟨i, l⟩
  have htrip : Summable (fun p : ℕ × ℕ =>
      a.toLp (i, p.1) * b.toLp (p.1, p.2) * c.toLp (p.2, l) * w p.1 * w p.2) :=
    summable_triple_aux a.toLp b.toLp c.toLp
      (lp1_summable_norm a.toLp) (lp1_summable_norm b.toLp) (lp1_summable_norm c.toLp) i l
  have lhs_eq : (mulA (mulA a b) c).toLp (i, l) =
      ∑' k, ∑' j, a.toLp (i, j) * b.toLp (j, k) * c.toLp (k, l) * w j * w k := by
    have hterm : ∀ k, (mulA a b).toLp (i, k) * c.toLp (k, l) * w k =
        ∑' j, a.toLp (i, j) * b.toLp (j, k) * c.toLp (k, l) * w j * w k := fun k => by
      have hinner : ∀ j, a.toLp (i, j) * b.toLp (j, k) * w j * c.toLp (k, l) * w k =
          a.toLp (i, j) * b.toLp (j, k) * c.toLp (k, l) * w j * w k := fun j => by ring
      calc (mulA a b).toLp (i, k) * c.toLp (k, l) * w k
          = (∑' j, a.toLp (i, j) * b.toLp (j, k) * w j) * c.toLp (k, l) * w k := rfl
        _ = ∑' j, a.toLp (i, j) * b.toLp (j, k) * w j * c.toLp (k, l) * w k := by
            rw [← tsum_mul_right, ← tsum_mul_right]
        _ = ∑' j, a.toLp (i, j) * b.toLp (j, k) * c.toLp (k, l) * w j * w k := tsum_congr hinner
    calc (mulA (mulA a b) c).toLp (i, l)
        = ∑' k, (mulA a b).toLp (i, k) * c.toLp (k, l) * w k := rfl
      _ = ∑' k, ∑' j, a.toLp (i, j) * b.toLp (j, k) * c.toLp (k, l) * w j * w k :=
          tsum_congr hterm
  have rhs_eq : (mulA a (mulA b c)).toLp (i, l) =
      ∑' j, ∑' k, a.toLp (i, j) * b.toLp (j, k) * c.toLp (k, l) * w j * w k := by
    have hterm : ∀ j, a.toLp (i, j) * (mulA b c).toLp (j, l) * w j =
        ∑' k, a.toLp (i, j) * b.toLp (j, k) * c.toLp (k, l) * w j * w k := fun j => by
      have hinner : ∀ k, a.toLp (i, j) * (b.toLp (j, k) * c.toLp (k, l) * w k) * w j =
          a.toLp (i, j) * b.toLp (j, k) * c.toLp (k, l) * w j * w k := fun k => by ring
      calc a.toLp (i, j) * (mulA b c).toLp (j, l) * w j
          = a.toLp (i, j) * (∑' k, b.toLp (j, k) * c.toLp (k, l) * w k) * w j := rfl
        _ = ∑' k, a.toLp (i, j) * (b.toLp (j, k) * c.toLp (k, l) * w k) * w j := by
            rw [← tsum_mul_left, ← tsum_mul_right]
        _ = ∑' k, a.toLp (i, j) * b.toLp (j, k) * c.toLp (k, l) * w j * w k := tsum_congr hinner
    calc (mulA a (mulA b c)).toLp (i, l)
        = ∑' j, a.toLp (i, j) * (mulA b c).toLp (j, l) * w j := rfl
      _ = ∑' j, ∑' k, a.toLp (i, j) * b.toLp (j, k) * c.toLp (k, l) * w j * w k :=
          tsum_congr hterm
  rw [lhs_eq, rhs_eq]
  exact htrip.tsum_comm'
    (fun j => htrip.comp_injective (i := fun k => (j, k)) (fun k₁ k₂ h => (Prod.mk.inj h).2))
    (fun k => htrip.comp_injective (i := fun j => (j, k)) (fun j₁ j₂ h => (Prod.mk.inj h).1))

noncomputable instance : NonUnitalNormedRing A where
  add a b := ⟨a.toLp + b.toLp⟩
  add_assoc a b c := A.ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add a := A.ext (zero_add _)
  add_zero a := A.ext (add_zero _)
  nsmul n a := ⟨n • a.toLp⟩
  nsmul_zero a := A.ext (zero_nsmul _)
  nsmul_succ n a := A.ext (succ_nsmul _ _)
  neg a := ⟨-a.toLp⟩
  sub a b := ⟨a.toLp - b.toLp⟩
  sub_eq_add_neg a b := A.ext (sub_eq_add_neg _ _)
  zsmul n a := ⟨n • a.toLp⟩
  zsmul_zero' a := A.ext (zero_zsmul _)
  zsmul_succ' n a := A.ext (by
    show ((n.succ : ℤ) • a.toLp) = (n : ℤ) • a.toLp + a.toLp
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n a := A.ext (by
    show (Int.negSucc n • a.toLp) = -((n.succ : ℤ) • a.toLp)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ])
  neg_add_cancel a := A.ext (neg_add_cancel _)
  add_comm a b := A.ext (add_comm _ _)
  norm a := ‖a.toLp‖
  dist a b := dist a.toLp b.toLp
  edist a b := edist a.toLp b.toLp
  dist_self a := dist_self a.toLp
  dist_comm a b := dist_comm a.toLp b.toLp
  dist_triangle a b c := dist_triangle a.toLp b.toLp c.toLp
  edist_dist a b := edist_dist a.toLp b.toLp
  eq_of_dist_eq_zero h := A.ext (eq_of_dist_eq_zero h)
  dist_eq a b := by
    show dist a.toLp b.toLp = ‖-a.toLp + b.toLp‖
    rw [dist_eq_norm, norm_sub_rev, neg_add_eq_sub]
  mul := mulA
  mul_assoc := mulA_assoc
  zero_mul a := A.ext (lp.ext (funext fun ⟨i, k⟩ => by
    show mulFun ⟨0⟩ a (i, k) = (0 : A0) (i, k)
    simp [mulFun]))
  mul_zero a := A.ext (lp.ext (funext fun ⟨i, k⟩ => by
    show mulFun a ⟨0⟩ (i, k) = (0 : A0) (i, k)
    simp [mulFun]))
  left_distrib a b c := by
    apply A.ext
    ext ⟨i, k⟩
    have h1 := summable_mul_row a b (i, k)
    have h2 := summable_mul_row a c (i, k)
    have hadd : ∀ j, a.toLp (i, j) * (b.toLp + c.toLp) (j, k) * w j =
        a.toLp (i, j) * b.toLp (j, k) * w j + a.toLp (i, j) * c.toLp (j, k) * w j :=
      fun j => by rw [lp.coeFn_add, Pi.add_apply]; ring
    calc mulFun a ⟨b.toLp + c.toLp⟩ (i, k)
        = ∑' j, a.toLp (i, j) * (b.toLp + c.toLp) (j, k) * w j := rfl
      _ = ∑' j, (a.toLp (i, j) * b.toLp (j, k) * w j +
            a.toLp (i, j) * c.toLp (j, k) * w j) := tsum_congr hadd
      _ = mulFun a b (i, k) + mulFun a c (i, k) := h1.tsum_add h2
  right_distrib a b c := by
    apply A.ext
    ext ⟨i, k⟩
    have h1 := summable_mul_row a c (i, k)
    have h2 := summable_mul_row b c (i, k)
    have hadd : ∀ j, (a.toLp + b.toLp) (i, j) * c.toLp (j, k) * w j =
        a.toLp (i, j) * c.toLp (j, k) * w j + b.toLp (i, j) * c.toLp (j, k) * w j :=
      fun j => by rw [lp.coeFn_add, Pi.add_apply]; ring
    calc mulFun ⟨a.toLp + b.toLp⟩ c (i, k)
        = ∑' j, (a.toLp + b.toLp) (i, j) * c.toLp (j, k) * w j := rfl
      _ = ∑' j, (a.toLp (i, j) * c.toLp (j, k) * w j +
            b.toLp (i, j) * c.toLp (j, k) * w j) := tsum_congr hadd
      _ = mulFun a c (i, k) + mulFun b c (i, k) := h1.tsum_add h2
  norm_mul_le := norm_mulA_le

noncomputable instance : Module ℝ A where
  smul r a := ⟨r • a.toLp⟩
  one_smul a := A.ext (one_smul ℝ _)
  mul_smul r s a := A.ext (mul_smul r s _)
  smul_zero r := A.ext (by show r • (0 : A0) = 0; exact smul_zero r)
  smul_add r a b := A.ext (by show r • (a.toLp + b.toLp) = r • a.toLp + r • b.toLp; exact smul_add r _ _)
  add_smul r s a := A.ext (by show (r + s) • a.toLp = r • a.toLp + s • a.toLp; exact add_smul r s _)
  zero_smul a := A.ext (by show (0 : ℝ) • a.toLp = 0; exact zero_smul ℝ _)

noncomputable instance : NormedSpace ℝ A where
  norm_smul_le r a := by
    show ‖r • a.toLp‖ ≤ ‖r‖ * ‖a.toLp‖
    exact norm_smul_le r a.toLp

noncomputable instance : CompleteSpace A := by
  let e : A ≃ᵢ A0 :=
    { toFun := A.toLp
      invFun := A.mk
      left_inv := fun ⟨_⟩ => rfl
      right_inv := fun _ => rfl
      isometry_toFun := Isometry.of_dist_eq fun _ _ => rfl }
  exact (e.completeSpace_iff).2 inferInstance

lemma toLp_mul (a b : A) (p : ℕ × ℕ) : (a * b).toLp p = mulFun a b p := rfl
lemma toLp_add (a b : A) (p : ℕ × ℕ) : (a + b).toLp p = a.toLp p + b.toLp p := rfl
lemma toLp_zero (p : ℕ × ℕ) : (0 : A).toLp p = 0 := rfl
lemma toLp_smul (r : ℝ) (a : A) (p : ℕ × ℕ) : (r • a).toLp p = r * a.toLp p := rfl

instance : IsScalarTower ℝ A A where
  smul_assoc r a b := by
    apply A.ext
    ext ⟨i, k⟩
    have h1 : ((r • a) • b).toLp (i, k) = mulFun (r • a) b (i, k) := rfl
    have h2 : (r • (a • b)).toLp (i, k) = r * mulFun a b (i, k) := rfl
    rw [h1, h2]
    have hmul : ∀ j, (r • a).toLp (i, j) * b.toLp (j, k) * w j =
        r * (a.toLp (i, j) * b.toLp (j, k) * w j) := fun j => by rw [toLp_smul]; ring
    calc mulFun (r • a) b (i, k)
        = ∑' j, (r • a).toLp (i, j) * b.toLp (j, k) * w j := rfl
      _ = ∑' j, r * (a.toLp (i, j) * b.toLp (j, k) * w j) := tsum_congr hmul
      _ = r * mulFun a b (i, k) := tsum_mul_left

instance : SMulCommClass ℝ A A where
  smul_comm r a b := by
    apply A.ext
    ext ⟨i, k⟩
    have h1 : (r • (a • b)).toLp (i, k) = r * mulFun a b (i, k) := rfl
    have h2 : (a • (r • b)).toLp (i, k) = mulFun a (r • b) (i, k) := rfl
    rw [h1, h2]
    have hmul : ∀ j, r * (a.toLp (i, j) * b.toLp (j, k) * w j) =
        a.toLp (i, j) * (r • b).toLp (j, k) * w j := fun j => by rw [toLp_smul]; ring
    calc r * mulFun a b (i, k)
        = ∑' j, r * (a.toLp (i, j) * b.toLp (j, k) * w j) := tsum_mul_left.symm
      _ = ∑' j, a.toLp (i, j) * (r • b).toLp (j, k) * w j := tsum_congr hmul
      _ = mulFun a (r • b) (i, k) := rfl

lemma summable_act_prod_aux (f : ℕ × ℕ → ℝ) (x : ℕ → ℝ)
    (hf : Summable (fun p => ‖f p‖)) (hx : Summable (fun j => ‖x j‖)) :
    Summable (fun p : ℕ × ℕ => ‖f (p.1, p.2) * x p.2 * w p.2‖) := by
  let φ : ℕ × ℕ → (ℕ × ℕ) × ℕ := fun p => (p, p.2)
  have hφ : Function.Injective φ := fun _ _ h => (Prod.mk.inj h).1
  have hprod : Summable (fun q : (ℕ × ℕ) × ℕ => ‖f q.1‖ * ‖x q.2‖) :=
    hf.mul_of_nonneg hx (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hcomp := hprod.comp_injective hφ
  refine hcomp.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (w_nonneg p.2)]
  exact mul_le_of_le_one_right (by positivity) (w_le_one p.2)

lemma summable_act_row_aux (f : ℕ × ℕ → ℝ) (x : ℕ → ℝ)
    (hf : Summable (fun p => ‖f p‖)) (hx : Summable (fun j => ‖x j‖)) (i : ℕ) :
    Summable (fun j => f (i, j) * x j * w j) := by
  have h : Summable (fun j => ‖f (i, j) * x j * w j‖) :=
    (summable_act_prod_aux f x hf hx).comp_injective (i := fun j => (i, j))
      (fun j₁ j₂ hj => (Prod.mk.inj hj).2)
  exact Summable.of_norm h

lemma norm_act_aux (f : ℕ × ℕ → ℝ) (x : ℕ → ℝ)
    (hf : Summable (fun p => ‖f p‖)) (hx : Summable (fun j => ‖x j‖)) :
    Summable (fun i : ℕ => ‖∑' j, f (i, j) * x j * w j‖) ∧
      ∑' i : ℕ, ‖∑' j, f (i, j) * x j * w j‖ ≤ (∑' p, ‖f p‖) * (∑' j, ‖x j‖) := by
  let φ : ℕ × ℕ → (ℕ × ℕ) × ℕ := fun p => (p, p.2)
  have hφ : Function.Injective φ := fun _ _ h => (Prod.mk.inj h).1
  have hmat := summable_act_prod_aux f x hf hx
  have hrow : ∀ i, Summable (fun j => ‖f (i, j) * x j * w j‖) :=
    fun i => (summable_act_row_aux f x hf hx i).norm
  have hfib := hmat.hasSum.prod_fiberwise fun i => (hrow i).hasSum
  have hsum_i : Summable (fun i : ℕ => ∑' j : ℕ, ‖f (i, j) * x j * w j‖) := hfib.summable
  have hmem : Summable (fun i : ℕ => ‖∑' j, f (i, j) * x j * w j‖) :=
    hsum_i.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => norm_tsum_le_tsum_norm (hrow i))
  refine ⟨hmem, ?_⟩
  have hprod : Summable (fun q : (ℕ × ℕ) × ℕ => ‖f q.1‖ * ‖x q.2‖) :=
    hf.mul_of_nonneg hx (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have htsum_prod : ∑' q : (ℕ × ℕ) × ℕ, ‖f q.1‖ * ‖x q.2‖ =
      (∑' p, ‖f p‖) * (∑' j, ‖x j‖) :=
    tsum_mul_tsum_nonneg hf hx hprod
  have hcomp := hprod.comp_injective hφ
  have hle_i : ∀ i : ℕ,
      ‖∑' j, f (i, j) * x j * w j‖ ≤ ∑' j : ℕ, ‖f (i, j) * x j * w j‖ :=
    fun i => norm_tsum_le_tsum_norm (hrow i)
  have hle_p : ∀ p : ℕ × ℕ,
      ‖f (p.1, p.2) * x p.2 * w p.2‖ ≤ ‖f (p.1, p.2)‖ * ‖x p.2‖ := fun p => by
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (w_nonneg p.2)]
    exact mul_le_of_le_one_right (by positivity) (w_le_one p.2)
  calc ∑' i : ℕ, ‖∑' j, f (i, j) * x j * w j‖
      ≤ ∑' i : ℕ, ∑' j : ℕ, ‖f (i, j) * x j * w j‖ :=
        Summable.tsum_le_tsum hle_i hmem hsum_i
    _ = ∑' p : ℕ × ℕ, ‖f (p.1, p.2) * x p.2 * w p.2‖ := hfib.tsum_eq
    _ ≤ ∑' p : ℕ × ℕ, ‖f (p.1, p.2)‖ * ‖x p.2‖ :=
        Summable.tsum_le_tsum hle_p hmat hcomp
    _ ≤ ∑' q : (ℕ × ℕ) × ℕ, ‖f q.1‖ * ‖x q.2‖ :=
        Summable.tsum_le_tsum_of_inj φ hφ (fun _ _ => by positivity) (fun _ => le_rfl) hcomp hprod
    _ = (∑' p, ‖f p‖) * (∑' j, ‖x j‖) := htsum_prod

lemma summable_act_row (a : A) (x : E) (i : ℕ) :
    Summable (fun j => a.toLp (i, j) * x j * w j) :=
  summable_act_row_aux a.toLp x (lp1_summable_norm a.toLp) (lp1_summable_norm x) i

noncomputable def actFun (a : A) (x : E) (i : ℕ) : ℝ :=
  ∑' j, a.toLp (i, j) * x j * w j

lemma memℓp_act (a : A) (x : E) : Memℓp (actFun a x) 1 := by
  apply memℓp_gen
  simp only [ENNReal.toReal_one, Real.rpow_one]
  exact (norm_act_aux a.toLp x (lp1_summable_norm a.toLp) (lp1_summable_norm x)).1

noncomputable def actE (a : A) (x : E) : E := ⟨actFun a x, memℓp_act a x⟩

lemma norm_actE_le (a : A) (x : E) : ‖actE a x‖ ≤ ‖a‖ * ‖x‖ := by
  have hna : ‖a‖ = ‖a.toLp‖ := rfl
  rw [hna, lp1_norm_eq, lp1_norm_eq, lp1_norm_eq]
  exact (norm_act_aux a.toLp x (lp1_summable_norm a.toLp) (lp1_summable_norm x)).2

noncomputable def actCLM (a : A) : E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := actE a
      map_add' := fun x y => by
        ext i
        have hadd : ∀ j, a.toLp (i, j) * (x + y) j * w j =
            a.toLp (i, j) * x j * w j + a.toLp (i, j) * y j * w j :=
          fun j => by rw [lp.coeFn_add, Pi.add_apply]; ring
        calc (actE a (x + y)) i = ∑' j, a.toLp (i, j) * (x + y) j * w j := rfl
          _ = ∑' j, (a.toLp (i, j) * x j * w j + a.toLp (i, j) * y j * w j) := tsum_congr hadd
          _ = (actE a x) i + (actE a y) i :=
              (summable_act_row a x i).tsum_add (summable_act_row a y i)
      map_smul' := fun r x => by
        ext i
        have hmul : ∀ j, a.toLp (i, j) * (r • x) j * w j =
            r * (a.toLp (i, j) * x j * w j) :=
          fun j => by rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring
        calc (actE a (r • x)) i = ∑' j, a.toLp (i, j) * (r • x) j * w j := rfl
          _ = ∑' j, r * (a.toLp (i, j) * x j * w j) := tsum_congr hmul
          _ = r * (actE a x) i := tsum_mul_left }
    ‖a‖ (norm_actE_le a)

lemma summable_act_triple_aux (f g : ℕ × ℕ → ℝ) (x : ℕ → ℝ)
    (hf : Summable (fun p => ‖f p‖)) (hg : Summable (fun p => ‖g p‖))
    (hx : Summable (fun j => ‖x j‖)) (i : ℕ) :
    Summable (fun p : ℕ × ℕ => f (i, p.1) * g (p.1, p.2) * x p.2 * w p.1 * w p.2) := by
  let φ : ℕ × ℕ → (ℕ × ℕ) × (ℕ × ℕ) × ℕ := fun p => ((i, p.1), ((p.1, p.2), p.2))
  have hφ : Function.Injective φ := by
    rintro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ h
    simp only [φ, Prod.mk.injEq] at h
    rcases h with ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    rfl
  have hgx : Summable (fun q : (ℕ × ℕ) × ℕ => ‖g q.1‖ * ‖x q.2‖) :=
    hg.mul_of_nonneg hx (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hfgx : Summable (fun q : (ℕ × ℕ) × (ℕ × ℕ) × ℕ =>
      ‖f q.1‖ * (‖g q.2.1‖ * ‖x q.2.2‖)) :=
    hf.mul_of_nonneg hgx (fun _ => norm_nonneg _) (fun _ => by positivity)
  have hcomp := hfgx.comp_injective hφ
  refine Summable.of_norm (hcomp.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_))
  rw [norm_mul, norm_mul, norm_mul, norm_mul,
    Real.norm_of_nonneg (w_nonneg p.1), Real.norm_of_nonneg (w_nonneg p.2)]
  calc ‖f (i, p.1)‖ * ‖g (p.1, p.2)‖ * ‖x p.2‖ * w p.1 * w p.2
      ≤ ‖f (i, p.1)‖ * ‖g (p.1, p.2)‖ * ‖x p.2‖ * w p.1 :=
        mul_le_of_le_one_right (mul_nonneg (by positivity) (w_nonneg p.1)) (w_le_one p.2)
    _ ≤ ‖f (i, p.1)‖ * ‖g (p.1, p.2)‖ * ‖x p.2‖ :=
        mul_le_of_le_one_right (by positivity) (w_le_one p.1)
    _ = ‖f (i, p.1)‖ * (‖g (p.1, p.2)‖ * ‖x p.2‖) := by ring

noncomputable def actHom : A →ₙₐ[ℝ] (E →L[ℝ] E) where
  toFun := actCLM
  map_smul' r a := by
    ext x i
    simp only [MonoidHom.id_apply, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    have hmul : ∀ j, (r • a).toLp (i, j) * x j * w j = r * (a.toLp (i, j) * x j * w j) :=
      fun j => by rw [toLp_smul]; ring
    calc (actCLM (r • a) x) i
        = ∑' j, (r • a).toLp (i, j) * x j * w j := rfl
      _ = ∑' j, r * (a.toLp (i, j) * x j * w j) := tsum_congr hmul
      _ = r * ∑' j, a.toLp (i, j) * x j * w j := tsum_mul_left
      _ = r * (actCLM a x) i := rfl
  map_zero' := by
    ext x i
    have hl : (actCLM 0 x) i = ∑' j, (0 : A).toLp (i, j) * x j * w j := rfl
    have hr : ((0 : E →L[ℝ] E) x) i = 0 := rfl
    rw [hl, hr]
    have h0 : ∀ j, (0 : A).toLp (i, j) * x j * w j = 0 := fun j => by
      rw [toLp_zero, zero_mul, zero_mul]
    rw [tsum_congr h0, tsum_zero]
  map_add' a b := by
    ext x i
    have hl : (actCLM (a + b) x) i = actFun (a + b) x i := rfl
    have hr : ((actCLM a + actCLM b) x) i = actFun a x i + actFun b x i := rfl
    rw [hl, hr]
    have hadd : ∀ j, (a + b).toLp (i, j) * x j * w j =
        a.toLp (i, j) * x j * w j + b.toLp (i, j) * x j * w j := fun j => by
      rw [toLp_add]
      ring
    calc actFun (a + b) x i
        = ∑' j, (a + b).toLp (i, j) * x j * w j := rfl
      _ = ∑' j, (a.toLp (i, j) * x j * w j + b.toLp (i, j) * x j * w j) := tsum_congr hadd
      _ = (∑' j, a.toLp (i, j) * x j * w j) + (∑' j, b.toLp (i, j) * x j * w j) :=
          (summable_act_row a x i).tsum_add (summable_act_row b x i)
      _ = actFun a x i + actFun b x i := rfl
  map_mul' a b := by
    ext x i
    have hl : (actCLM (a * b) x) i = actFun (a * b) x i := rfl
    have hr : ((actCLM a * actCLM b) x) i = actFun a (actE b x) i := rfl
    rw [hl, hr]
    have htrip : Summable (fun p : ℕ × ℕ =>
        a.toLp (i, p.1) * b.toLp (p.1, p.2) * x p.2 * w p.1 * w p.2) :=
      summable_act_triple_aux a.toLp b.toLp x
        (lp1_summable_norm a.toLp) (lp1_summable_norm b.toLp) (lp1_summable_norm x) i
    have lhs_eq : actFun (a * b) x i =
        ∑' k, ∑' j, a.toLp (i, j) * b.toLp (j, k) * x k * w j * w k := by
      have hterm : ∀ k, (a * b).toLp (i, k) * x k * w k =
          ∑' j, a.toLp (i, j) * b.toLp (j, k) * x k * w j * w k := fun k => by
        rw [toLp_mul]
        have hinner : ∀ j, a.toLp (i, j) * b.toLp (j, k) * w j * x k * w k =
            a.toLp (i, j) * b.toLp (j, k) * x k * w j * w k := fun j => by ring
        calc mulFun a b (i, k) * x k * w k
            = (∑' j, a.toLp (i, j) * b.toLp (j, k) * w j) * x k * w k := rfl
          _ = ∑' j, a.toLp (i, j) * b.toLp (j, k) * w j * x k * w k := by
              rw [← tsum_mul_right, ← tsum_mul_right]
          _ = ∑' j, a.toLp (i, j) * b.toLp (j, k) * x k * w j * w k := tsum_congr hinner
      calc actFun (a * b) x i
          = ∑' k, (a * b).toLp (i, k) * x k * w k := rfl
        _ = ∑' k, ∑' j, a.toLp (i, j) * b.toLp (j, k) * x k * w j * w k := tsum_congr hterm
    have rhs_eq : actFun a (actE b x) i =
        ∑' j, ∑' k, a.toLp (i, j) * b.toLp (j, k) * x k * w j * w k := by
      have hterm : ∀ j, a.toLp (i, j) * actE b x j * w j =
          ∑' k, a.toLp (i, j) * b.toLp (j, k) * x k * w j * w k := fun j => by
        have hact : actE b x j = actFun b x j := rfl
        rw [hact]
        have hinner : ∀ k, a.toLp (i, j) * (b.toLp (j, k) * x k * w k) * w j =
            a.toLp (i, j) * b.toLp (j, k) * x k * w j * w k := fun k => by ring
        calc a.toLp (i, j) * actFun b x j * w j
            = a.toLp (i, j) * (∑' k, b.toLp (j, k) * x k * w k) * w j := rfl
          _ = ∑' k, a.toLp (i, j) * (b.toLp (j, k) * x k * w k) * w j := by
              rw [← tsum_mul_left, ← tsum_mul_right]
          _ = ∑' k, a.toLp (i, j) * b.toLp (j, k) * x k * w j * w k := tsum_congr hinner
      calc actFun a (actE b x) i
          = ∑' j, a.toLp (i, j) * actE b x j * w j := rfl
        _ = ∑' j, ∑' k, a.toLp (i, j) * b.toLp (j, k) * x k * w j * w k := tsum_congr hterm
    rw [lhs_eq, rhs_eq]
    exact htrip.tsum_comm'
      (fun j => htrip.comp_injective (i := fun k => (j, k)) (fun k₁ k₂ h => (Prod.mk.inj h).2))
      (fun k => htrip.comp_injective (i := fun j => (j, k)) (fun j₁ j₂ h => (Prod.mk.inj h).1))

end OMA_mo_297860

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297860.main) := by
  classical
  intro hmain
  have hE_nontriv : Nontrivial OMA_mo_297860.E := by
    refine ⟨⟨lp.single 1 0 (1 : ℝ), 0, ?_⟩⟩
    intro h
    have h0 := congr_arg (fun z : OMA_mo_297860.E => z 0) h
    simp at h0
  have hbound : ∃ C : ℝ, ∀ (a : OMA_mo_297860.A) (x : OMA_mo_297860.E),
      ‖OMA_mo_297860.actHom a x‖ ≤ C * ‖a‖ * ‖x‖ := by
    refine ⟨1, fun a x => ?_⟩
    rw [one_mul]
    exact OMA_mo_297860.norm_actE_le a x
  have hirred : OMA.S_mo_297860.IrreducibleAction
      (fun (a : OMA_mo_297860.A) (x : OMA_mo_297860.E) => OMA_mo_297860.actHom a x) := by
    intro x hx y
    have hex : ∃ j₀ : ℕ, x j₀ ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hx (lp.ext (funext hnone))
    obtain ⟨j₀, hj₀⟩ := hex
    let c : ℝ := (j₀ + 1 : ℝ) / x j₀
    let g : ℕ × ℕ → ℝ := fun p => if p.2 = j₀ then c * y p.1 else 0
    have hmem : Memℓp g 1 := by
      apply memℓp_gen
      simp only [ENNReal.toReal_one, Real.rpow_one]
      have hsum_y : Summable (fun i : ℕ => ‖g (i, j₀)‖) := by
        have hy := (OMA_mo_297860.lp1_summable_norm y).mul_left ‖c‖
        refine hy.congr (fun i => ?_)
        simp [g, norm_mul]
      let f_emb : ℕ → ℕ × ℕ := fun i => (i, j₀)
      have hf_inj : Function.Injective f_emb := fun _ _ h => (Prod.mk.inj h).1
      have hzero : ∀ p : ℕ × ℕ, p ∉ Set.range f_emb → ‖g p‖ = 0 := by
        intro p hp
        have hp2 : p.2 ≠ j₀ := fun heq => hp ⟨p.1, Prod.ext rfl heq.symm⟩
        simp [g, hp2]
      exact (hf_inj.summable_iff hzero).1 hsum_y
    refine ⟨⟨⟨g, hmem⟩⟩, ?_⟩
    ext i
    change OMA_mo_297860.actFun ⟨⟨g, hmem⟩⟩ x i = y i
    unfold OMA_mo_297860.actFun
    rw [tsum_eq_single j₀]
    · simp only [g, ↓reduceIte, c, OMA_mo_297860.w]
      have hpos : (j₀ + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hj₀, hpos]
    · intro j hj
      simp [g, hj]
  obtain ⟨ι, U, ⟨s, hs, hcap⟩, hirredU⟩ :=
    hmain ℝ OMA_mo_297860.A OMA_mo_297860.E OMA_mo_297860.actHom hbound hirred
  have hcap_compl : (⋂ n, s n)ᶜ ∈ (U : Filter ι) :=
    Ultrafilter.compl_mem_iff_notMem.mpr hcap
  let t : ℕ → Set ι := fun n => (⋂ k ≤ n, s k) ∩ (⋂ m, s m)ᶜ
  have ht_mem : ∀ n, t n ∈ (U : Filter ι) := fun n =>
    Filter.inter_mem ((Filter.biInter_mem (Set.finite_le_nat n)).2 (fun k _ => hs k)) hcap_compl
  have ht_anti : Antitone t := by
    intro m n hmn i hi
    refine ⟨Set.mem_iInter₂.2 (fun k hk => Set.mem_iInter₂.1 hi.1 k (le_trans hk hmn)), hi.2⟩
  have ht_empty : ∀ i : ι, ∃ n, i ∉ t n := by
    intro i
    by_contra hall
    push Not at hall
    have his : i ∈ ⋂ m, s m := Set.mem_iInter.2 fun m => Set.mem_iInter₂.1 (hall m).1 m le_rfl
    exact (hall 0).2 his
  let idx : ι → ℕ := fun i => Nat.find (ht_empty i)
  have hidx_gt : ∀ N i, i ∈ t N → N < idx i := by
    intro N i hiN
    by_contra hle
    push Not at hle
    exact (Nat.find_spec (ht_empty i)) (ht_anti hle hiN)
  let x : ι → OMA_mo_297860.E := fun i => lp.single 1 (idx i) (1 : ℝ)
  let y : ι → OMA_mo_297860.E := fun _ => lp.single 1 0 (1 : ℝ)
  have hx_norm : ∀ i, ‖x i‖ = 1 := fun i => by
    dsimp [x]
    rw [lp.norm_single (by norm_num : (0 : ENNReal) < 1), norm_one]
  have hx_bdd : OMA.S_mo_297860.NormBounded x := ⟨1, fun i => (hx_norm i).le⟩
  have hx_nlim : ¬ Filter.Tendsto (fun i => ‖x i‖) (U : Filter ι) (nhds 0) := by
    have hfun : (fun i => ‖x i‖) = fun _ => (1 : ℝ) := funext hx_norm
    rw [hfun, tendsto_const_nhds_iff]
    norm_num
  have hy_bdd : OMA.S_mo_297860.NormBounded y := by
    refine ⟨1, fun _ => ?_⟩
    dsimp [y]
    rw [lp.norm_single (by norm_num : (0 : ENNReal) < 1), norm_one]
  obtain ⟨a, ⟨C, hC⟩, hlim⟩ := hirredU x hx_bdd hx_nlim y hy_bdd
  have hev : {i : ι | ‖OMA_mo_297860.actHom (a i) (x i) - y i‖ < (1 / 2 : ℝ)} ∈
      (U : Filter ι) := by
    have hball := hlim (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
    refine Filter.mem_of_superset hball fun i hi => ?_
    simpa [Metric.mem_ball, dist_zero_right, abs_norm] using hi
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * max C 0)
  obtain ⟨i, hi_t, hi_lim⟩ := Filter.nonempty_of_mem (Filter.inter_mem (ht_mem N) hev)
  have hidx : N < idx i := hidx_gt N i hi_t
  have h0_le : ‖(OMA_mo_297860.actHom (a i) (x i) - y i) 0‖ ≤
      ‖OMA_mo_297860.actHom (a i) (x i) - y i‖ :=
    lp.norm_apply_le_norm (by norm_num) _ 0
  have hact0 : (OMA_mo_297860.actHom (a i) (x i)) 0 =
      (a i).toLp (0, idx i) * OMA_mo_297860.w (idx i) := by
    change OMA_mo_297860.actFun (a i) (x i) 0 = _
    unfold OMA_mo_297860.actFun
    rw [tsum_eq_single (idx i)]
    · simp [x, lp.single_apply]
    · intro j hj
      simp [x, lp.single_apply, hj]
  have hy0 : (y i) 0 = 1 := by simp [y, lp.single_apply]
  have hsub0 : |(a i).toLp (0, idx i) * OMA_mo_297860.w (idx i) - 1| < 1 / 2 := by
    have hlt := lt_of_le_of_lt h0_le hi_lim
    simpa [lp.coeFn_sub, hact0, hy0, Real.norm_eq_abs] using hlt
  have hw_pos : 0 < OMA_mo_297860.w (idx i) := by unfold OMA_mo_297860.w; positivity
  have habs_gt : 1 / 2 < |(a i).toLp (0, idx i)| * OMA_mo_297860.w (idx i) := by
    have htri : 1 - |(a i).toLp (0, idx i) * OMA_mo_297860.w (idx i)| ≤
        |(a i).toLp (0, idx i) * OMA_mo_297860.w (idx i) - 1| := by
      have := abs_sub_abs_le_abs_sub (1 : ℝ) ((a i).toLp (0, idx i) * OMA_mo_297860.w (idx i))
      simpa [abs_sub_comm, abs_one] using this
    rw [abs_mul, abs_of_pos hw_pos] at htri
    linarith
  have hcoord_gt : (idx i + 1 : ℝ) / 2 < |(a i).toLp (0, idx i)| := by
    unfold OMA_mo_297860.w at habs_gt
    have hpos : (0 : ℝ) < idx i + 1 := by positivity
    rw [← div_eq_mul_inv, lt_div_iff₀ hpos] at habs_gt
    linarith
  have hnorm_ge : |(a i).toLp (0, idx i)| ≤ ‖a i‖ := by
    change ‖(a i).toLp (0, idx i)‖ ≤ ‖(a i).toLp‖
    exact lp.norm_apply_le_norm (by norm_num) _ (0, idx i)
  have hidx_real : (N : ℝ) < idx i := Nat.cast_lt.mpr hidx
  have hC_lt : C < (idx i + 1 : ℝ) / 2 := by
    have h1 : 2 * C ≤ 2 * max C 0 := by gcongr; exact le_max_left C 0
    linarith
  linarith [hC i]
