import OMAStatements.S_mo_279824

open scoped BigOperators commutatorElement

namespace OMA.P_mo_279824

open OMA.S_mo_279824

abbrev D8 := DihedralGroup 4

private lemma d8_twoGen : TwoGen D8 := by
  refine ⟨DihedralGroup.r 1, DihedralGroup.sr 0, ?_⟩
  rw [eq_top_iff]
  intro x _
  have hr1 : DihedralGroup.r (1 : ZMod 4) ∈
      Subgroup.closure ({DihedralGroup.r 1, DihedralGroup.sr 0} : Set D8) :=
    Subgroup.subset_closure (by simp)
  have hsr0 : DihedralGroup.sr (0 : ZMod 4) ∈
      Subgroup.closure ({DihedralGroup.r 1, DihedralGroup.sr 0} : Set D8) :=
    Subgroup.subset_closure (by simp)
  have hr_pow : ∀ k : ℕ, DihedralGroup.r (k : ZMod 4) ∈
      Subgroup.closure ({DihedralGroup.r 1, DihedralGroup.sr 0} : Set D8) := by
    intro k
    induction k with
    | zero => exact Subgroup.one_mem _
    | succ k ih =>
      have heq : DihedralGroup.r ((k + 1 : ℕ) : ZMod 4) =
          DihedralGroup.r (k : ZMod 4) * DihedralGroup.r (1 : ZMod 4) := by
        simp [DihedralGroup.r_mul_r]
      rw [heq]
      exact Subgroup.mul_mem _ ih hr1
  cases x with
  | r i =>
    have hi : DihedralGroup.r i = DihedralGroup.r ((i.val : ℕ) : ZMod 4) := by simp
    rw [hi]
    exact hr_pow i.val
  | sr i =>
    have hsr : DihedralGroup.sr i = DihedralGroup.sr 0 * DihedralGroup.r i := by
      simp [DihedralGroup.sr_mul_r]
    rw [hsr]
    refine Subgroup.mul_mem _ hsr0 ?_
    have hi : DihedralGroup.r i = DihedralGroup.r ((i.val : ℕ) : ZMod 4) := by simp
    rw [hi]
    exact hr_pow i.val

private def d8CenterSubgroup : Subgroup D8 where
  carrier := {d : D8 | d = DihedralGroup.r 0 ∨ d = DihedralGroup.r 2}
  one_mem' := Or.inl rfl
  mul_mem' := by decide
  inv_mem' := by decide

private lemma d8_commutator_mem (x y : D8) : ⁅x, y⁆ ∈ d8CenterSubgroup := by
  change x * y * x⁻¹ * y⁻¹ = DihedralGroup.r 0 ∨ x * y * x⁻¹ * y⁻¹ = DihedralGroup.r 2
  revert x y
  decide

private lemma d8_metabelian : Metabelian D8 := by
  unfold Metabelian
  rw [derivedSeries_succ, derivedSeries_one, eq_bot_iff]
  have hle : commutator D8 ≤ d8CenterSubgroup := by
    change ⁅(⊤ : Subgroup D8), (⊤ : Subgroup D8)⁆ ≤ d8CenterSubgroup
    rw [Subgroup.commutator_le]
    intro x _ y _
    exact d8_commutator_mem x y
  refine le_trans (Subgroup.commutator_mono hle hle) ?_
  rw [Subgroup.commutator_le]
  intro x hx y hy
  change x * y * x⁻¹ * y⁻¹ = 1
  change x = DihedralGroup.r 0 ∨ x = DihedralGroup.r 2 at hx
  change y = DihedralGroup.r 0 ∨ y = DihedralGroup.r 2 at hy
  revert x y hx hy
  decide

private lemma d8_pow_four (d : D8) : d ^ 4 = 1 := by
  revert d; decide

private lemma d8_cube_center (d : D8) :
    d ^ 3 = DihedralGroup.r 0 ∨ d ^ 3 = DihedralGroup.r 2 →
      d = DihedralGroup.r 0 ∨ d = DihedralGroup.r 2 := by
  revert d; decide

private lemma d8_mem_center_of_odd_pow {d : D8} {u : ℕ} (hu : Odd u)
    (hdu : d ^ u ∈ d8CenterSubgroup) : d ∈ d8CenterSubgroup := by
  have hpow : d ^ u = d ^ (u % 4) := by
    conv_lhs => rw [← Nat.div_add_mod u 4]
    rw [pow_add, pow_mul, d8_pow_four, one_pow, one_mul]
  rw [hpow] at hdu
  have hmod : u % 4 = 1 ∨ u % 4 = 3 := by
    obtain ⟨k, rfl⟩ := hu
    omega
  change d = DihedralGroup.r 0 ∨ d = DihedralGroup.r 2
  change d ^ (u % 4) = DihedralGroup.r 0 ∨ d ^ (u % 4) = DihedralGroup.r 2 at hdu
  rcases hmod with h1 | h3
  · rw [h1, pow_one] at hdu; exact hdu
  · rw [h3] at hdu; exact d8_cube_center d hdu

private lemma d8_conj_of_mem_center {d e : D8} (hd : d ∈ d8CenterSubgroup) :
    d * e * d⁻¹ = e := by
  change d = DihedralGroup.r 0 ∨ d = DihedralGroup.r 2 at hd
  revert d e hd; decide

private lemma d8_r2_pow_odd {u : ℕ} (hu : Odd u) :
    (DihedralGroup.r (2 : ZMod 4)) ^ u = DihedralGroup.r 2 := by
  obtain ⟨k, rfl⟩ := hu
  have hr2 : (DihedralGroup.r (2 : ZMod 4)) ^ 2 = 1 := by decide
  rw [pow_add, pow_mul, hr2, one_pow, one_mul, pow_one]

private lemma d8_r2_ne_one : (DihedralGroup.r (2 : ZMod 4)) ≠ 1 := by decide

private lemma d8_comm_r1_sr0 :
    DihedralGroup.r (1 : ZMod 4) * DihedralGroup.sr 0 *
      (DihedralGroup.r 1)⁻¹ * (DihedralGroup.sr 0)⁻¹ = DihedralGroup.r 2 := by decide

private lemma no_centerless_metabelian_surj
    (P : Type) [Group P] [Finite P]
    (hmeta : Metabelian P) (hZ : Subgroup.center P = ⊥)
    (f : P →* D8) (hsurj : Function.Surjective f) : False := by
  have : Fintype P := Fintype.ofFinite P
  let A : Subgroup P := derivedSeries P 1
  have hA_norm : A.Normal := derivedSeries_normal P 1
  have hA_comm_elem : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x := by
    intro x hx y hy
    have hmem : ⁅x, y⁆ ∈ derivedSeries P 2 := by
      rw [derivedSeries_succ]
      exact Subgroup.commutator_mem_commutator hx hy
    rw [hmeta, Subgroup.mem_bot] at hmem
    have : x * y * x⁻¹ * y⁻¹ = 1 := hmem
    calc
      x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
      _ = 1 * (y * x) := by rw [this]
      _ = y * x := one_mul _
  let : CommGroup A :=
    { (inferInstance : Group A) with
      mul_comm := fun x y => Subtype.ext (hA_comm_elem x.1 x.2 y.1 y.2) }
  have hfA : ∀ a ∈ A, f a ∈ d8CenterSubgroup := by
    have hle : A ≤ d8CenterSubgroup.comap f := by
      change ⁅(⊤ : Subgroup P), (⊤ : Subgroup P)⁆ ≤ d8CenterSubgroup.comap f
      rw [Subgroup.commutator_le]
      intro x _ y _
      change f (x * y * x⁻¹ * y⁻¹) ∈ d8CenterSubgroup
      rw [map_mul, map_mul, map_mul, map_inv, map_inv]
      exact d8_commutator_mem (f x) (f y)
    exact fun a ha => hle ha
  obtain ⟨e, u, hu_odd, hcardP⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.card_pos (α := P)).ne'
  have hP_pow : ∀ g : P, g ^ (2 ^ e * u) = 1 := by
    intro g
    rw [← hcardP, Nat.card_eq_fintype_card]
    exact pow_card_eq_one
  let Q := P ⧸ A
  have hQ_comm : ∀ q₁ q₂ : Q, q₁ * q₂ = q₂ * q₁ := by
    intro q₁ q₂
    refine QuotientGroup.induction_on q₁ fun g₁ => ?_
    refine QuotientGroup.induction_on q₂ fun g₂ => ?_
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    have hcomm : ⁅g₂⁻¹, g₁⁻¹⁆ ∈ A := by
      change ⁅g₂⁻¹, g₁⁻¹⁆ ∈ derivedSeries P 1
      rw [derivedSeries_one]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have heq : (g₁ * g₂)⁻¹ * (g₂ * g₁) = ⁅g₂⁻¹, g₁⁻¹⁆ := by
      change (g₁ * g₂)⁻¹ * (g₂ * g₁) = g₂⁻¹ * g₁⁻¹ * (g₂⁻¹)⁻¹ * (g₁⁻¹)⁻¹
      group
    rw [heq]
    exact hcomm
  let : CommGroup Q :=
    { (inferInstance : Group Q) with
      mul_comm := hQ_comm }
  have hQ_pow : ∀ q : Q, q ^ (2 ^ e * u) = 1 := by
    intro q
    refine QuotientGroup.induction_on q fun g => ?_
    change (QuotientGroup.mk' A g) ^ (2 ^ e * u) = 1
    rw [← map_pow, hP_pow g, map_one]
  let A₂ : Subgroup A :=
    { carrier := {a : A | a ^ (2 ^ e) = 1}
      one_mem' := one_pow _
      mul_mem' := fun ha hb => by
        show (_ * _) ^ (2 ^ e) = 1
        rw [mul_pow, ha, hb, one_mul]
      inv_mem' := fun ha => by
        show (_⁻¹) ^ (2 ^ e) = 1
        rw [inv_pow, ha, inv_one] }
  let : CommGroup A₂ := inferInstance
  let Q₂ : Subgroup Q :=
    { carrier := {q : Q | q ^ (2 ^ e) = 1}
      one_mem' := one_pow _
      mul_mem' := fun ha hb => by
        show (_ * _) ^ (2 ^ e) = 1
        rw [mul_pow, ha, hb, one_mul]
      inv_mem' := fun ha => by
        show (_⁻¹) ^ (2 ^ e) = 1
        rw [inv_pow, ha, inv_one] }
  let Qodd : Subgroup Q :=
    { carrier := {q : Q | q ^ u = 1}
      one_mem' := one_pow _
      mul_mem' := fun ha hb => by
        show (_ * _) ^ u = 1
        rw [mul_pow, ha, hb, one_mul]
      inv_mem' := fun ha => by
        show (_⁻¹) ^ u = 1
        rw [inv_pow, ha, inv_one] }
  have : Fintype Qodd := Fintype.ofFinite Qodd
  have hcop : Nat.Coprime (2 ^ e) u := by
    refine Nat.Coprime.pow_left e ?_
    rw [Nat.prime_two.coprime_iff_not_dvd]
    exact fun h2u => by
      obtain ⟨k, rfl⟩ := hu_odd
      omega
  have hQ_decomp : ∀ q : Q, ∃ q2 : Q₂, ∃ qo : Qodd, q = q2.1 * qo.1 := by
    intro q
    have hbez : (1 : ℤ) = (2 ^ e : ℕ) * Nat.gcdA (2 ^ e) u + u * Nat.gcdB (2 ^ e) u := by
      have h := Nat.gcd_eq_gcd_ab (2 ^ e) u
      rw [hcop.gcd_eq_one] at h
      exact_mod_cast h
    set s : ℤ := Nat.gcdA (2 ^ e) u
    set t : ℤ := Nat.gcdB (2 ^ e) u
    have hq_zpow : q ^ ((2 ^ e * u : ℕ) : ℤ) = 1 := by
      rw [zpow_natCast]
      exact hQ_pow q
    have hq2_mem : q ^ ((u : ℤ) * t) ∈ Q₂ := by
      show (q ^ ((u : ℤ) * t)) ^ (2 ^ e) = 1
      rw [← zpow_natCast, ← zpow_mul]
      have hexp : (u : ℤ) * t * (2 ^ e : ℕ) = ((2 ^ e * u : ℕ) : ℤ) * t := by push_cast; ring
      rw [hexp, zpow_mul, hq_zpow, one_zpow]
    have hqo_mem : q ^ (((2 ^ e : ℕ) : ℤ) * s) ∈ Qodd := by
      show (q ^ (((2 ^ e : ℕ) : ℤ) * s)) ^ u = 1
      rw [← zpow_natCast, ← zpow_mul]
      have hexp : ((2 ^ e : ℕ) : ℤ) * s * (u : ℕ) = ((2 ^ e * u : ℕ) : ℤ) * s := by
        push_cast; ring
      rw [hexp, zpow_mul, hq_zpow, one_zpow]
    refine ⟨⟨q ^ ((u : ℤ) * t), hq2_mem⟩, ⟨q ^ (((2 ^ e : ℕ) : ℤ) * s), hqo_mem⟩, ?_⟩
    rw [← zpow_add]
    have hexp : (u : ℤ) * t + ((2 ^ e : ℕ) : ℤ) * s = 1 := by linarith
    rw [hexp, zpow_one]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hQodd_odd : Odd (Nat.card Qodd) := by
    rw [Nat.odd_iff]
    by_contra hne
    have h2dvd : 2 ∣ Fintype.card Qodd := by
      rw [← Nat.card_eq_fintype_card]
      omega
    obtain ⟨q, hq_ord⟩ := exists_prime_orderOf_dvd_card 2 h2dvd
    have hqu : q ^ u = 1 := Subtype.ext q.2
    have h2u : 2 ∣ u := hq_ord ▸ orderOf_dvd_of_pow_eq_one hqu
    obtain ⟨k, rfl⟩ := hu_odd
    omega
  have hconj_eq : ∀ g₁ g₂ : P, (QuotientGroup.mk g₁ : Q) = QuotientGroup.mk g₂ →
      ∀ a : A, g₁ * a.1 * g₁⁻¹ = g₂ * a.1 * g₂⁻¹ := by
    intro g₁ g₂ hq a
    have hmem : g₁⁻¹ * g₂ ∈ A := QuotientGroup.eq.mp hq
    have hcomm := hA_comm_elem (g₁⁻¹ * g₂) hmem a.1 a.2
    symm
    calc
      g₂ * a.1 * g₂⁻¹ = g₁ * ((g₁⁻¹ * g₂) * a.1) * g₂⁻¹ := by group
      _ = g₁ * (a.1 * (g₁⁻¹ * g₂)) * g₂⁻¹ := by rw [hcomm]
      _ = g₁ * a.1 * g₁⁻¹ := by group
  let conjP : P → A₂ → A₂ := fun g a =>
    ⟨⟨g * a.1.1 * g⁻¹, hA_norm.conj_mem a.1.1 a.1.2 g⟩, by
      show (⟨g * a.1.1 * g⁻¹, _⟩ : A) ^ (2 ^ e) = 1
      apply Subtype.ext
      have ha_pow : a.1.1 ^ (2 ^ e) = 1 := by
        simpa using congrArg Subtype.val a.2
      rw [Subgroup.coe_pow]
      change (g * a.1.1 * g⁻¹) ^ (2 ^ e) = 1
      rw [conj_pow, ha_pow, mul_one, mul_inv_cancel]⟩
  let conjQ : Q → A₂ → A₂ := fun q a =>
    Quotient.liftOn' q (fun g => conjP g a) (fun g₁ g₂ hrel => by
      apply Subtype.ext
      apply Subtype.ext
      exact hconj_eq g₁ g₂ (Quotient.sound' hrel) a.1)
  have conjQ_mk : ∀ (g : P) (a : A₂), (conjQ (QuotientGroup.mk g) a).1.1 = g * a.1.1 * g⁻¹ :=
    fun _ _ => rfl
  have conjQ_one : ∀ a : A₂, conjQ 1 a = a := by
    intro a
    apply Subtype.ext; apply Subtype.ext
    change (1 : P) * a.1.1 * 1⁻¹ = a.1.1
    simp
  have conjQ_mul : ∀ (q₁ q₂ : Q) (a : A₂), conjQ (q₁ * q₂) a = conjQ q₁ (conjQ q₂ a) := by
    intro q₁ q₂ a
    refine QuotientGroup.induction_on q₁ fun g₁ => ?_
    refine QuotientGroup.induction_on q₂ fun g₂ => ?_
    apply Subtype.ext; apply Subtype.ext
    change (g₁ * g₂) * a.1.1 * (g₁ * g₂)⁻¹ = g₁ * (g₂ * a.1.1 * g₂⁻¹) * g₁⁻¹
    group
  have conjQ_map_one : ∀ q : Q, conjQ q 1 = 1 := by
    intro q
    refine QuotientGroup.induction_on q fun g => ?_
    apply Subtype.ext; apply Subtype.ext
    change g * 1 * g⁻¹ = 1
    simp
  have conjQ_map_mul : ∀ (q : Q) (a b : A₂), conjQ q (a * b) = conjQ q a * conjQ q b := by
    intro q a b
    refine QuotientGroup.induction_on q fun g => ?_
    apply Subtype.ext; apply Subtype.ext
    change g * (a.1.1 * b.1.1) * g⁻¹ = (g * a.1.1 * g⁻¹) * (g * b.1.1 * g⁻¹)
    group
  let Φ : A₂ → A₂ := fun a => ∏ q : Qodd, conjQ q.1 a
  have hΦ_one : Φ 1 = 1 := by
    simp [Φ, conjQ_map_one]
  have hΦ_mul : ∀ a b : A₂, Φ (a * b) = Φ a * Φ b := by
    intro a b
    simp [Φ, conjQ_map_mul, Finset.prod_mul_distrib]
  have hΦ_inv : ∀ a : A₂, Φ a⁻¹ = (Φ a)⁻¹ := by
    intro a
    apply eq_inv_of_mul_eq_one_left
    rw [← hΦ_mul, inv_mul_cancel, hΦ_one]
  have hΦ_fix_odd : ∀ (q : Qodd) (a : A₂), conjQ q.1 (Φ a) = Φ a := by
    intro q a
    dsimp only [Φ]
    have hhom : ∀ (s : Finset Qodd) (h : Qodd → A₂),
        conjQ q.1 (∏ r ∈ s, h r) = ∏ r ∈ s, conjQ q.1 (h r) := by
      intro s h
      classical
      induction s using Finset.induction with
      | empty => simp [conjQ_map_one]
      | insert x s hx ih =>
        rw [Finset.prod_insert hx, Finset.prod_insert hx, conjQ_map_mul, ih]
    rw [hhom]
    simp_rw [← conjQ_mul]
    exact Fintype.prod_equiv (Equiv.mulLeft q) _ _ (fun _ => rfl)
  have hΦ_comm : ∀ (q : Q) (a : A₂), conjQ q (Φ a) = Φ (conjQ q a) := by
    intro q a
    dsimp only [Φ]
    have hhom : ∀ (s : Finset Qodd) (h : Qodd → A₂),
        conjQ q (∏ r ∈ s, h r) = ∏ r ∈ s, conjQ q (h r) := by
      intro s h
      classical
      induction s using Finset.induction with
      | empty => simp [conjQ_map_one]
      | insert x s hx ih =>
        rw [Finset.prod_insert hx, Finset.prod_insert hx, conjQ_map_mul, ih]
    rw [hhom]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [← conjQ_mul, ← conjQ_mul, mul_comm q r.1]
  let C : Subgroup A₂ :=
    { carrier := Set.range Φ
      one_mem' := ⟨1, hΦ_one⟩
      mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, hΦ_mul a b⟩
      inv_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a⁻¹, hΦ_inv a⟩ }
  have hC_pgrp : IsPGroup 2 C := by
    rw [isPGroup_iff_pow_pow_eq_one]
    intro c
    refine ⟨e, ?_⟩
    apply Subtype.ext; apply Subtype.ext
    have hc : c.1.1 ^ (2 ^ e) = 1 := c.1.2
    simpa [Subgroup.coe_pow] using hc
  have hQ2_pgrp : IsPGroup 2 Q₂ := by
    rw [isPGroup_iff_pow_pow_eq_one]
    intro q
    exact ⟨e, Subtype.ext q.2⟩
  have hf_conj_odd : ∀ (q : Qodd) (a : A₂), f (conjQ q.1 a).1.1 = f a.1.1 := by
    intro q a
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective q.1
    have hgu : g ^ u ∈ A := by
      have : (QuotientGroup.mk' A g) ^ u = 1 := by
        change (QuotientGroup.mk g : Q) ^ u = 1
        rw [hg]
        exact q.2
      rw [← map_pow] at this
      exact (QuotientGroup.eq_one_iff _).mp this
    have hfg_u : (f g) ^ u ∈ d8CenterSubgroup := by
      rw [← map_pow]
      exact hfA (g ^ u) hgu
    have hfg : f g ∈ d8CenterSubgroup := d8_mem_center_of_odd_pow hu_odd hfg_u
    rw [← hg, conjQ_mk, map_mul, map_mul, map_inv]
    exact d8_conj_of_mem_center hfg
  obtain ⟨x₀, hx₀⟩ := hsurj (DihedralGroup.r 1)
  obtain ⟨y₀, hy₀⟩ := hsurj (DihedralGroup.sr 0)
  let a₁ : A :=
    ⟨x₀ * y₀ * x₀⁻¹ * y₀⁻¹, by
      change ⁅x₀, y₀⁆ ∈ derivedSeries P 1
      rw [derivedSeries_one]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩
  have hfa1 : f a₁.1 = DihedralGroup.r 2 := by
    change f (x₀ * y₀ * x₀⁻¹ * y₀⁻¹) = DihedralGroup.r 2
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hx₀, hy₀]
    exact d8_comm_r1_sr0
  let a₀ : A₂ :=
    ⟨a₁ ^ u, by
      show (a₁ ^ u) ^ (2 ^ e) = 1
      apply Subtype.ext
      rw [← pow_mul, mul_comm u (2 ^ e), Subgroup.coe_pow]
      exact hP_pow a₁.1⟩
  have hfa0 : f a₀.1.1 = DihedralGroup.r 2 := by
    have : a₀.1.1 = a₁.1 ^ u := by
      change ((a₁ ^ u : A) : P) = a₁.1 ^ u
      simp
    rw [this, map_pow, hfa1]
    exact d8_r2_pow_odd hu_odd
  have hfΦa0 : f (Φ a₀).1.1 = DihedralGroup.r 2 := by
    have hprod : ∀ s : Finset Qodd,
        f ((∏ r ∈ s, conjQ r.1 a₀ : A₂).1.1) = (DihedralGroup.r 2) ^ s.card := by
      intro s
      classical
      induction s using Finset.induction with
      | empty => simp
      | insert x s hx ih =>
        rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
        change f ((conjQ x.1 a₀).1.1 * (∏ r ∈ s, conjQ r.1 a₀ : A₂).1.1) =
          (DihedralGroup.r 2) ^ (s.card + 1)
        rw [map_mul, hf_conj_odd x a₀, hfa0, ih, pow_succ']
    dsimp only [Φ]
    rw [hprod Finset.univ, Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact d8_r2_pow_odd hQodd_odd
  have hΦa0_ne : Φ a₀ ≠ 1 := by
    intro h
    have : f (Φ a₀).1.1 = 1 := by rw [h]; exact map_one f
    rw [hfΦa0] at this
    exact d8_r2_ne_one this
  have hC_nontriv : Nontrivial C := by
    refine ⟨⟨⟨Φ a₀, a₀, rfl⟩, 1, ?_⟩⟩
    intro h
    exact hΦa0_ne (congrArg Subtype.val h)
  have h2dvdC : 2 ∣ Nat.card C := by
    rcases hC_pgrp.card_eq_or_dvd with h1 | h2
    · exfalso
      exact (Finite.one_lt_card (α := C)).ne' h1
    · exact h2
  let : MulAction Q₂ C :=
    { smul := fun q c => ⟨conjQ q.1 c.1, by
        obtain ⟨a, ha⟩ := c.2
        exact ⟨conjQ q.1 a, by rw [← ha, hΦ_comm]⟩⟩
      one_smul := fun c => Subtype.ext (conjQ_one c.1)
      mul_smul := fun q₁ q₂ c => Subtype.ext (conjQ_mul q₁.1 q₂.1 c.1) }
  have h1_fix : (1 : C) ∈ MulAction.fixedPoints Q₂ C := by
    intro q
    exact Subtype.ext (conjQ_map_one q.1)
  obtain ⟨z, hz_fix, h1_ne_z⟩ :=
    hQ2_pgrp.exists_fixed_point_of_prime_dvd_card_of_fixed_point C h2dvdC h1_fix
  have hzP_ne : z.1.1.1 ≠ 1 := by
    intro h
    apply h1_ne_z
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    exact h.symm
  have hzP_center : z.1.1.1 ∈ Subgroup.center P := by
    rw [Subgroup.mem_center_iff]
    intro g
    obtain ⟨q2, qo, hq⟩ := hQ_decomp (QuotientGroup.mk g)
    obtain ⟨a, ha⟩ := z.2
    have hfix_all : conjQ (QuotientGroup.mk g) z.1 = z.1 := by
      rw [hq, conjQ_mul]
      have hqo_fix : conjQ qo.1 z.1 = z.1 := by
        rw [← ha]
        exact hΦ_fix_odd qo a
      rw [hqo_fix]
      exact congrArg Subtype.val (hz_fix q2)
    have hconj : g * z.1.1.1 * g⁻¹ = z.1.1.1 := by
      have := congrArg (fun x : A₂ => x.1.1) hfix_all
      simpa [conjQ_mk] using this
    calc
      g * z.1.1.1 = (g * z.1.1.1 * g⁻¹) * g := by group
      _ = z.1.1.1 * g := by rw [hconj]
  rw [hZ, Subgroup.mem_bot] at hzP_center
  exact hzP_ne hzP_center

end OMA.P_mo_279824

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279824.main) := by
  intro hmain
  obtain ⟨P, hGrp, hFin, _, hMeta, hZ, f, hSurj⟩ :=
    hmain OMA.P_mo_279824.D8 OMA.P_mo_279824.d8_twoGen OMA.P_mo_279824.d8_metabelian
  exact OMA.P_mo_279824.no_centerless_metabelian_surj P hMeta hZ f hSurj
