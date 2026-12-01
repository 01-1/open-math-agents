import OMAStatements.S_mo_321490

namespace OMA.Proof_mo_321490

open OMA.S_mo_321490

private lemma p_pow_ne_zero (p n : ℕ) [Fact p.Prime] : (p : ℤ_[p]) ^ n ≠ 0 :=
  pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

private lemma mem_congruence_iff (p n : ℕ) [Fact p.Prime]
    (g : (Matrix (Fin 2) (Fin 2) ℤ_[p])ˣ) :
    g ∈ congruence p n ↔
      (p : ℤ_[p]) ^ n ∣ g.1 0 0 - 1 ∧
      (p : ℤ_[p]) ^ n ∣ g.1 0 1 ∧
      (p : ℤ_[p]) ^ n ∣ g.1 1 0 ∧
      (p : ℤ_[p]) ^ n ∣ g.1 1 1 - 1 := by
  rw [congruence, MonoidHom.mem_ker, Units.ext_iff]
  simp only [Units.coe_map, Units.val_one]
  have hmat : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n)),
      M = 1 ↔ ∀ i j : Fin 2, M i j = (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) i j :=
    fun _ => Matrix.ext_iff.symm
  rw [hmat, Fin.forall_fin_two]
  simp only [Fin.forall_fin_two, Matrix.one_apply]
  have hdvd : ∀ x : ℤ_[p], PadicInt.toZModPow n (p := p) x = 0 ↔ (p : ℤ_[p]) ^ n ∣ x := by
    intro x
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  have hdvd1 : ∀ x : ℤ_[p], PadicInt.toZModPow n (p := p) x = 1 ↔ (p : ℤ_[p]) ^ n ∣ x - 1 := by
    intro x
    rw [← sub_eq_zero, ← map_one (PadicInt.toZModPow n (p := p)), ← map_sub, hdvd]
  simp [hdvd, hdvd1, and_assoc]

private lemma congruence_succ_le (p n : ℕ) [Fact p.Prime] :
    congruence p (n + 1) ≤ congruence p n := by
  intro g hg
  rw [mem_congruence_iff] at hg ⊢
  have hpow : (p : ℤ_[p]) ^ n ∣ (p : ℤ_[p]) ^ (n + 1) := pow_dvd_pow (p : ℤ_[p]) (Nat.le_succ n)
  exact ⟨hpow.trans hg.1, hpow.trans hg.2.1, hpow.trans hg.2.2.1, hpow.trans hg.2.2.2⟩

private lemma isUnit_one_add_p_pow_mul (p n : ℕ) [Fact p.Prime] (hn : 0 < n) (x : ℤ_[p]) :
    IsUnit (1 + (p : ℤ_[p]) ^ n * x) := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker]
  have hp0 : PadicInt.toZMod (p : ℤ_[p]) = 0 := by
    rw [map_natCast, ZMod.natCast_self]
  rw [map_add, map_one, map_mul, map_pow, hp0, zero_pow hn.ne', zero_mul, add_zero]
  exact one_ne_zero

private noncomputable def elemU (p n : ℕ) [Fact p.Prime] (y : ℤ_[p]) :
    (Matrix (Fin 2) (Fin 2) ℤ_[p])ˣ where
  val := !![1, (p : ℤ_[p]) ^ n * y; 0, 1]
  inv := !![1, -((p : ℤ_[p]) ^ n * y); 0, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma elemU_mem (p n : ℕ) [Fact p.Prime] (y : ℤ_[p]) :
    elemU p n y ∈ congruence p n := by
  rw [mem_congruence_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [elemU]

private noncomputable def elemL (p n : ℕ) [Fact p.Prime] (z : ℤ_[p]) :
    (Matrix (Fin 2) (Fin 2) ℤ_[p])ˣ where
  val := !![1, 0; (p : ℤ_[p]) ^ n * z, 1]
  inv := !![1, 0; -((p : ℤ_[p]) ^ n * z), 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma elemL_mem (p n : ℕ) [Fact p.Prime] (z : ℤ_[p]) :
    elemL p n z ∈ congruence p n := by
  rw [mem_congruence_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [elemL]

private noncomputable def elemD (p n : ℕ) [Fact p.Prime] (hn : 0 < n) (x : ℤ_[p]) :
    (Matrix (Fin 2) (Fin 2) ℤ_[p])ˣ :=
  let u := (isUnit_one_add_p_pow_mul p n hn x).unit
  { val := !![u.1, 0; 0, 1]
    inv := !![(u⁻¹).1, 0; 0, 1]
    val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp
    inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp }

private lemma elemD_mem (p n : ℕ) [Fact p.Prime] (hn : 0 < n) (x : ℤ_[p]) :
    elemD p n hn x ∈ congruence p n := by
  rw [mem_congruence_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [elemD]

private noncomputable def scalarUnit {p : ℕ} [Fact p.Prime] (u : ℤ_[p]ˣ) :
    (Matrix (Fin 2) (Fin 2) ℤ_[p])ˣ where
  val := !![u.1, 0; 0, u.1]
  inv := !![(u⁻¹).1, 0; 0, (u⁻¹).1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma scalarUnit_mem (p n : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ)
    (hu : (p : ℤ_[p]) ^ n ∣ u.1 - 1) :
    scalarUnit u ∈ congruence p n := by
  rw [mem_congruence_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [scalarUnit, hu]

private lemma mem_center_congruence_iff (p n : ℕ) [Fact p.Prime]
    (g : ↥(congruence p n)) :
    g ∈ Subgroup.center ↥(congruence p n) ↔
      g.1.1 0 1 = 0 ∧ g.1.1 1 0 = 0 ∧ g.1.1 0 0 = g.1.1 1 1 := by
  constructor
  · intro hg
    rw [Subgroup.mem_center_iff] at hg
    have hu1 := congr_arg (fun x : ↥(congruence p n) => x.1.1) (hg ⟨elemU p n 1, elemU_mem p n 1⟩)
    have hu2 := congr_arg (fun x : ↥(congruence p n) => x.1.1) (hg ⟨elemL p n 1, elemL_mem p n 1⟩)
    have h00_1 := congr_fun (congr_fun hu1 0) 0
    have h01_1 := congr_fun (congr_fun hu1 0) 1
    have h00_2 := congr_fun (congr_fun hu2 0) 0
    simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, elemU, elemL,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_one, mul_zero, one_mul, zero_mul, add_zero] at h00_1 h01_1 h00_2
    have hpn : (p : ℤ_[p]) ^ n ≠ 0 := p_pow_ne_zero p n
    have h10 : g.1.1 1 0 = 0 := by
      have hmul : (p : ℤ_[p]) ^ n * g.1.1 1 0 = 0 := by linear_combination h00_1
      exact (mul_eq_zero.mp hmul).resolve_left hpn
    have h01 : g.1.1 0 1 = 0 := by
      have hmul : (p : ℤ_[p]) ^ n * g.1.1 0 1 = 0 := by linear_combination -h00_2
      exact (mul_eq_zero.mp hmul).resolve_left hpn
    have hdiag : g.1.1 0 0 = g.1.1 1 1 := by
      have hmul : (p : ℤ_[p]) ^ n * (g.1.1 0 0 - g.1.1 1 1) = 0 := by linear_combination -h01_1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hpn)
    exact ⟨h01, h10, hdiag⟩
  · rintro ⟨h01, h10, hdiag⟩
    rw [Subgroup.mem_center_iff]
    intro k
    ext i j
    simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [h01, h10, hdiag, mul_comm]

private noncomputable def divPow (p n : ℕ) [Fact p.Prime] (x : ℤ_[p]) : ℤ_[p] := by
  classical exact if h : (p : ℤ_[p]) ^ n ∣ x then Classical.choose h else 0

private lemma mul_divPow (p n : ℕ) [Fact p.Prime] {x : ℤ_[p]} (h : (p : ℤ_[p]) ^ n ∣ x) :
    (p : ℤ_[p]) ^ n * divPow p n x = x := by
  classical
  rw [divPow, dif_pos h]
  exact (Classical.choose_spec h).symm

private lemma divPow_mul (p n : ℕ) [Fact p.Prime] (a : ℤ_[p]) :
    divPow p n ((p : ℤ_[p]) ^ n * a) = a := by
  have h : (p : ℤ_[p]) ^ n ∣ (p : ℤ_[p]) ^ n * a := dvd_mul_right _ _
  exact mul_left_cancel₀ (p_pow_ne_zero p n) (mul_divPow p n h)

private lemma toZModPow_one_p (p : ℕ) [Fact p.Prime] :
    PadicInt.toZModPow 1 (p := p) (p : ℤ_[p]) = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, pow_one, Ideal.mem_span_singleton]

private noncomputable def phiFun (p n : ℕ) [Fact p.Prime] (g : ↥(congruence p n)) :
    Multiplicative (ZMod (p ^ 1) × ZMod (p ^ 1) × ZMod (p ^ 1)) :=
  let π := PadicInt.toZModPow 1 (p := p)
  Multiplicative.ofAdd
    (π (divPow p n (g.1.1 0 0 - 1) - divPow p n (g.1.1 1 1 - 1)),
     π (divPow p n (g.1.1 0 1)),
     π (divPow p n (g.1.1 1 0)))

private noncomputable def phi (p n : ℕ) [Fact p.Prime] (hn : 0 < n) :
    ↥(congruence p n) →* Multiplicative (ZMod (p ^ 1) × ZMod (p ^ 1) × ZMod (p ^ 1)) where
  toFun := phiFun p n
  map_one' := by
    simp only [phiFun, OneMemClass.coe_one, Units.val_one, Matrix.one_apply, Fin.isValue,
      sub_self, ite_true, zero_ne_one, ite_false]
    have h0 : divPow p n (0 : ℤ_[p]) = 0 := by simpa using divPow_mul p n 0
    simp [h0]
  map_mul' g₁ g₂ := by
    have hg₁ := (mem_congruence_iff p n g₁.1).mp g₁.2
    have hg₂ := (mem_congruence_iff p n g₂.1).mp g₂.2
    set a₁ := divPow p n (g₁.1.1 0 0 - 1)
    set b₁ := divPow p n (g₁.1.1 0 1)
    set c₁ := divPow p n (g₁.1.1 1 0)
    set d₁ := divPow p n (g₁.1.1 1 1 - 1)
    set a₂ := divPow p n (g₂.1.1 0 0 - 1)
    set b₂ := divPow p n (g₂.1.1 0 1)
    set c₂ := divPow p n (g₂.1.1 1 0)
    set d₂ := divPow p n (g₂.1.1 1 1 - 1)
    have ha₁ : g₁.1.1 0 0 = 1 + (p : ℤ_[p]) ^ n * a₁ := by
      have h := mul_divPow p n hg₁.1; change (p : ℤ_[p]) ^ n * a₁ = g₁.1.1 0 0 - 1 at h
      linear_combination -h
    have hb₁ : g₁.1.1 0 1 = (p : ℤ_[p]) ^ n * b₁ := (mul_divPow p n hg₁.2.1).symm
    have hc₁ : g₁.1.1 1 0 = (p : ℤ_[p]) ^ n * c₁ := (mul_divPow p n hg₁.2.2.1).symm
    have hd₁ : g₁.1.1 1 1 = 1 + (p : ℤ_[p]) ^ n * d₁ := by
      have h := mul_divPow p n hg₁.2.2.2; change (p : ℤ_[p]) ^ n * d₁ = g₁.1.1 1 1 - 1 at h
      linear_combination -h
    have ha₂ : g₂.1.1 0 0 = 1 + (p : ℤ_[p]) ^ n * a₂ := by
      have h := mul_divPow p n hg₂.1; change (p : ℤ_[p]) ^ n * a₂ = g₂.1.1 0 0 - 1 at h
      linear_combination -h
    have hb₂ : g₂.1.1 0 1 = (p : ℤ_[p]) ^ n * b₂ := (mul_divPow p n hg₂.2.1).symm
    have hc₂ : g₂.1.1 1 0 = (p : ℤ_[p]) ^ n * c₂ := (mul_divPow p n hg₂.2.2.1).symm
    have hd₂ : g₂.1.1 1 1 = 1 + (p : ℤ_[p]) ^ n * d₂ := by
      have h := mul_divPow p n hg₂.2.2.2; change (p : ℤ_[p]) ^ n * d₂ = g₂.1.1 1 1 - 1 at h
      linear_combination -h
    have e00 : (g₁ * g₂).1.1 0 0 - 1 =
        (p : ℤ_[p]) ^ n * (a₁ + a₂ + (p : ℤ_[p]) ^ n * (a₁ * a₂ + b₁ * c₂)) := by
      simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
        ha₁, hb₁, hc₂, ha₂]
      ring
    have e01 : (g₁ * g₂).1.1 0 1 =
        (p : ℤ_[p]) ^ n * (b₁ + b₂ + (p : ℤ_[p]) ^ n * (a₁ * b₂ + b₁ * d₂)) := by
      simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
        ha₁, hb₁, hb₂, hd₂]
      ring
    have e10 : (g₁ * g₂).1.1 1 0 =
        (p : ℤ_[p]) ^ n * (c₁ + c₂ + (p : ℤ_[p]) ^ n * (c₁ * a₂ + d₁ * c₂)) := by
      simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
        hc₁, hd₁, ha₂, hc₂]
      ring
    have e11 : (g₁ * g₂).1.1 1 1 - 1 =
        (p : ℤ_[p]) ^ n * (d₁ + d₂ + (p : ℤ_[p]) ^ n * (c₁ * b₂ + d₁ * d₂)) := by
      simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
        hc₁, hd₁, hb₂, hd₂]
      ring
    have hp1 : PadicInt.toZModPow 1 (p := p) ((p : ℤ_[p]) ^ n) = 0 := by
      rw [map_pow, toZModPow_one_p, zero_pow hn.ne']
    simp only [phiFun, e00, e01, e10, e11, divPow_mul, ← ofAdd_add]
    congr 1
    ext <;> simp [hp1] <;> ring

private lemma center_le_ker_phi (p n : ℕ) [Fact p.Prime] (hn : 0 < n) :
    Subgroup.center ↥(congruence p n) ≤ (phi p n hn).ker := by
  intro g hg
  rw [MonoidHom.mem_ker, phi]
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, phiFun]
  obtain ⟨h01, h10, hdiag⟩ := (mem_center_congruence_iff p n g).mp hg
  simp [h01, h10, hdiag, show divPow p n (0 : ℤ_[p]) = 0 by simpa using divPow_mul p n 0]

private lemma mem_range_of_phi_eq_one (p n : ℕ) [Fact p.Prime] (hn : 0 < n)
    (g : ↥(congruence p n)) (hphi : phi p n hn g = 1) :
    ∃ h : ↥(congruence p (n + 1)),
      QuotientGroup.mk' (Subgroup.center ↥(congruence p n))
        ⟨h.1, congruence_succ_le p n h.2⟩ =
      QuotientGroup.mk' (Subgroup.center ↥(congruence p n)) g := by
  simp only [phi, MonoidHom.coe_mk, OneHom.coe_mk, phiFun] at hphi
  have htuple : (PadicInt.toZModPow 1 (p := p) (divPow p n (g.1.1 0 0 - 1) - divPow p n (g.1.1 1 1 - 1)),
      PadicInt.toZModPow 1 (p := p) (divPow p n (g.1.1 0 1)),
      PadicInt.toZModPow 1 (p := p) (divPow p n (g.1.1 1 0))) = (0, 0, 0) :=
    Multiplicative.ofAdd.injective hphi
  have hdvd1 : ∀ x : ℤ_[p], PadicInt.toZModPow 1 (p := p) x = 0 ↔ (p : ℤ_[p]) ∣ x := by
    intro x
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, pow_one, Ideal.mem_span_singleton]
  have had : (p : ℤ_[p]) ∣ divPow p n (g.1.1 0 0 - 1) - divPow p n (g.1.1 1 1 - 1) :=
    (hdvd1 _).mp (congr_arg Prod.fst htuple)
  have hb : (p : ℤ_[p]) ∣ divPow p n (g.1.1 0 1) :=
    (hdvd1 _).mp (congr_arg (fun t => t.2.1) htuple)
  have hc : (p : ℤ_[p]) ∣ divPow p n (g.1.1 1 0) :=
    (hdvd1 _).mp (congr_arg (fun t => t.2.2) htuple)
  have hg_mem := (mem_congruence_iff p n g.1).mp g.2
  set d := divPow p n (g.1.1 1 1 - 1)
  set u := (isUnit_one_add_p_pow_mul p n hn d).unit
  have hu1 : u.1 - 1 = (p : ℤ_[p]) ^ n * d := by
    change (1 + (p : ℤ_[p]) ^ n * d) - 1 = _
    ring
  have hu_eq : u.1 = g.1.1 1 1 := by
    have hmul := mul_divPow p n hg_mem.2.2.2
    change (p : ℤ_[p]) ^ n * d = g.1.1 1 1 - 1 at hmul
    change 1 + (p : ℤ_[p]) ^ n * d = g.1.1 1 1
    linear_combination hmul
  let s : ↥(congruence p n) :=
    ⟨scalarUnit u, scalarUnit_mem p n u (by rw [hu1]; exact dvd_mul_right _ _)⟩
  have hsZ : s ∈ Subgroup.center ↥(congruence p n) := by
    rw [mem_center_congruence_iff]
    simp [s, scalarUnit]
  have hh_mem : (s⁻¹ * g).1 ∈ congruence p (n + 1) := by
    rw [mem_congruence_iff]
    have hs_inv : s.1⁻¹.1 = !![(u⁻¹).1, 0; 0, (u⁻¹).1] := rfl
    have hpow1 : (p : ℤ_[p]) ^ (n + 1) = (p : ℤ_[p]) ^ n * (p : ℤ_[p]) := pow_succ _ _
    have h00_eq : (s⁻¹ * g).1.1 0 0 - 1 = (u⁻¹).1 * (g.1.1 0 0 - u.1) := by
      change (s.1⁻¹.1 * g.1.1) 0 0 - 1 = _
      rw [hs_inv, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_mul, add_zero]
      calc (u⁻¹).1 * g.1.1 0 0 - 1
          = (u⁻¹).1 * g.1.1 0 0 - (u⁻¹).1 * u.1 := by simp
        _ = (u⁻¹).1 * (g.1.1 0 0 - u.1) := by ring
    have h01_eq : (s⁻¹ * g).1.1 0 1 = (u⁻¹).1 * g.1.1 0 1 := by
      change (s.1⁻¹.1 * g.1.1) 0 1 = _
      rw [hs_inv, Matrix.mul_apply, Fin.sum_univ_two]
      simp
    have h10_eq : (s⁻¹ * g).1.1 1 0 = (u⁻¹).1 * g.1.1 1 0 := by
      change (s.1⁻¹.1 * g.1.1) 1 0 = _
      rw [hs_inv, Matrix.mul_apply, Fin.sum_univ_two]
      simp
    have h11_eq : (s⁻¹ * g).1.1 1 1 - 1 = 0 := by
      change (s.1⁻¹.1 * g.1.1) 1 1 - 1 = 0
      rw [hs_inv, Matrix.mul_apply, Fin.sum_univ_two]
      simp [← hu_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h00_eq, hpow1]
      have hsub : g.1.1 0 0 - u.1 =
          (p : ℤ_[p]) ^ n * (divPow p n (g.1.1 0 0 - 1) - d) := by
        rw [mul_sub, mul_divPow p n hg_mem.1, hu_eq, mul_divPow p n hg_mem.2.2.2]
        ring
      rw [hsub]
      exact dvd_mul_of_dvd_right (mul_dvd_mul_left _ had) _
    · rw [h01_eq, hpow1, ← mul_divPow p n hg_mem.2.1]
      exact dvd_mul_of_dvd_right (mul_dvd_mul_left _ hb) _
    · rw [h10_eq, hpow1, ← mul_divPow p n hg_mem.2.2.1]
      exact dvd_mul_of_dvd_right (mul_dvd_mul_left _ hc) _
    · rw [h11_eq]
      exact dvd_zero _
  refine ⟨⟨(s⁻¹ * g).1, hh_mem⟩, ?_⟩
  simp only [QuotientGroup.coe_mk']
  rw [QuotientGroup.eq]
  have h1 : (⟨(s⁻¹ * g).1, congruence_succ_le p n hh_mem⟩ : ↥(congruence p n)) =
      s⁻¹ * g := Subtype.ext rfl
  rw [h1, mul_inv_rev, inv_inv, Subgroup.mem_center_iff.mp hsZ g⁻¹, mul_assoc,
    inv_mul_cancel, mul_one]
  exact hsZ

private lemma ker_phibar_eq_range (p n : ℕ) [Fact p.Prime] (hn : 0 < n) :
    (QuotientGroup.lift (Subgroup.center ↥(congruence p n)) (phi p n hn)
        (center_le_ker_phi p n hn)).ker =
      ((QuotientGroup.mk' (Subgroup.center ↥(congruence p n))).comp
        (Subgroup.inclusion (congruence_succ_le p n))).range := by
  let Z := Subgroup.center ↥(congruence p n)
  ext q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z q
  simp only [MonoidHom.mem_ker, QuotientGroup.lift_mk', MonoidHom.mem_range,
    MonoidHom.coe_comp, Function.comp_apply, QuotientGroup.coe_mk']
  constructor
  · exact mem_range_of_phi_eq_one p n hn g
  · rintro ⟨h, hh⟩
    have heq : (phi p n hn) g = (phi p n hn) ((Subgroup.inclusion (congruence_succ_le p n)) h) := by
      have h1 := congr_arg (QuotientGroup.lift Z (phi p n hn) (center_le_ker_phi p n hn)) hh.symm
      simpa using h1
    rw [heq]
    have hh_mem := (mem_congruence_iff p (n + 1) h.1).mp h.2
    have hpow1 : (p : ℤ_[p]) ^ (n + 1) = (p : ℤ_[p]) ^ n * (p : ℤ_[p]) := pow_succ _ _
    have hdiv_p : ∀ x : ℤ_[p], (p : ℤ_[p]) ^ (n + 1) ∣ x → (p : ℤ_[p]) ∣ divPow p n x := by
      intro x hx
      rw [hpow1] at hx
      obtain ⟨y, hy⟩ := hx
      rw [hy, mul_assoc, divPow_mul]
      exact dvd_mul_right _ _
    have hp1 : ∀ y : ℤ_[p], (p : ℤ_[p]) ∣ y → PadicInt.toZModPow 1 (p := p) y = 0 := by
      intro y hy
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, pow_one, Ideal.mem_span_singleton]
      exact hy
    simp only [phi, MonoidHom.coe_mk, OneHom.coe_mk, phiFun]
    have h00 := hdiv_p _ hh_mem.1
    have h11 := hdiv_p _ hh_mem.2.2.2
    have h01 := hdiv_p _ hh_mem.2.1
    have h10 := hdiv_p _ hh_mem.2.2.1
    simp [hp1 _ (dvd_sub h00 h11), hp1 _ h01, hp1 _ h10]

private lemma phibar_surjective (p n : ℕ) [Fact p.Prime] (hn : 0 < n) :
    Function.Surjective (QuotientGroup.lift (Subgroup.center ↥(congruence p n)) (phi p n hn)
      (center_le_ker_phi p n hn)) := by
  intro y
  obtain ⟨⟨x, y1, z⟩, rfl⟩ := Equiv.surjective Multiplicative.ofAdd y
  let g : ↥(congruence p n) :=
    ⟨elemD p n hn (x.val : ℤ_[p]) * elemU p n (y1.val : ℤ_[p]) * elemL p n (z.val : ℤ_[p]),
      Subgroup.mul_mem _ (Subgroup.mul_mem _ (elemD_mem p n hn _) (elemU_mem p n _))
        (elemL_mem p n _)⟩
  refine ⟨QuotientGroup.mk' (Subgroup.center ↥(congruence p n)) g, ?_⟩
  rw [QuotientGroup.coe_mk', QuotientGroup.lift_mk']
  have hphi_D : phi p n hn ⟨elemD p n hn (x.val : ℤ_[p]), elemD_mem p n hn _⟩ =
      Multiplicative.ofAdd (x, 0, 0) := by
    simp only [phi, MonoidHom.coe_mk, OneHom.coe_mk, phiFun, elemD]
    have h0 : divPow p n (0 : ℤ_[p]) = 0 := by simpa using divPow_mul p n 0
    simp [divPow_mul, h0]
  have hphi_U : phi p n hn ⟨elemU p n (y1.val : ℤ_[p]), elemU_mem p n _⟩ =
      Multiplicative.ofAdd (0, y1, 0) := by
    simp only [phi, MonoidHom.coe_mk, OneHom.coe_mk, phiFun, elemU]
    have h0 : divPow p n (0 : ℤ_[p]) = 0 := by simpa using divPow_mul p n 0
    simp [divPow_mul, h0]
  have hphi_L : phi p n hn ⟨elemL p n (z.val : ℤ_[p]), elemL_mem p n _⟩ =
      Multiplicative.ofAdd (0, 0, z) := by
    simp only [phi, MonoidHom.coe_mk, OneHom.coe_mk, phiFun, elemL]
    have h0 : divPow p n (0 : ℤ_[p]) = 0 := by simpa using divPow_mul p n 0
    simp [divPow_mul, h0]
  have hmul : g = ⟨elemD p n hn (x.val : ℤ_[p]), elemD_mem p n hn _⟩ *
      ⟨elemU p n (y1.val : ℤ_[p]), elemU_mem p n _⟩ *
      ⟨elemL p n (z.val : ℤ_[p]), elemL_mem p n _⟩ := rfl
  rw [hmul, map_mul, map_mul, hphi_D, hphi_U, hphi_L, ← ofAdd_add, ← ofAdd_add]
  congr 1
  ext <;> simp

end OMA.Proof_mo_321490

open OMA.S_mo_321490 OMA.Proof_mo_321490 in
theorem OMA.solution : type_of% @OMA.S_mo_321490.main := by
  intro p _ n hn
  refine ⟨congruence_succ_le p n, ?_⟩
  let Z := Subgroup.center ↥(congruence p n)
  refine ⟨?_, ?_⟩
  · ext g
    simp only [MonoidHom.mem_ker, MonoidHom.coe_comp, Function.comp_apply,
      QuotientGroup.coe_mk', QuotientGroup.eq_one_iff]
    rw [mem_center_congruence_iff p n, mem_center_congruence_iff p (n + 1)]
    rfl
  · rw [← ker_phibar_eq_range p n hn, Subgroup.index_ker,
      MonoidHom.range_eq_top.mpr (phibar_surjective p n hn),
      Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_congr Multiplicative.toAdd]
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod]
    have : NeZero (p ^ 1) := ⟨pow_ne_zero 1 (Fact.out : p.Prime).ne_zero⟩
    simp [ZMod.card, pow_three]
