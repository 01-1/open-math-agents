import OMAStatements.S_mo_298623

/-!
The Suzuki group uses the field with 64 elements and the automorphism $x \mapsto x^4$.
The two extensions apply the linear forms $v \mapsto [r^5](r^k v)$ for $k = 1, 7$
to von Puttkamer's cocycle, where $r^6 = r + 1$.
https://mathoverflow.net/questions/298623/central-extensions-of-suzuki-2-groups/300033
-/

namespace SuzukiCounterexample

open Polynomial

private noncomputable def poly : (ZMod 2)[X] := X ^ 6 + (X + 1)

private theorem small_degree : (X + 1 : (ZMod 2)[X]).degree < (6 : WithBot ℕ) := by
  rw [show (X + 1 : (ZMod 2)[X]).degree = 1 by simpa using
    (degree_X_add_C (1 : ZMod 2))]
  norm_num

private theorem poly_monic : poly.Monic := monic_X_pow_add small_degree

private theorem poly_degree : poly.natDegree = 6 := by
  have h : (X + 1 : (ZMod 2)[X]).natDegree < (X ^ 6 : (ZMod 2)[X]).natDegree := by
    rw [natDegree_X_pow, show (X + 1 : (ZMod 2)[X]).natDegree = 1 by simpa using
      (natDegree_X_add_C (1 : ZMod 2))]
    decide
  rw [poly, natDegree_add_eq_left_of_natDegree_lt h, natDegree_X_pow]

private abbrev F := AdjoinRoot poly

private noncomputable def r : F := AdjoinRoot.root poly

private noncomputable def coords : F ≃ₗ[ZMod 2] (Fin 6 → ZMod 2) :=
  (AdjoinRoot.powerBasis' poly_monic).basis.equivFun.trans
    (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr poly_degree).symm)

private instance : Finite F := Finite.of_injective coords coords.injective

private theorem field_card : Nat.card F = 64 := by
  rw [Nat.card_congr coords.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  decide

private instance : Nontrivial F := Finite.one_lt_card_iff_nontrivial.mp (by rw [field_card]; decide)

private instance : CharP F 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2

private theorem add_self_zero {R : Type*} [Ring R] [CharP R 2] (x : R) : x + x = 0 := by
  rw [← two_mul, CharP.ofNat_eq_zero R 2, zero_mul]

private theorem add_pow_two_pow {R : Type*} [CommRing R] [CharP R 2] (x y : R) (n : ℕ) :
    (x + y) ^ (2 ^ n) = x ^ (2 ^ n) + y ^ (2 ^ n) :=
  (iterateFrobenius R 2 n).map_add x y

private theorem add_square (x y : F) : (x + y)^2 = x^2 + y^2 := add_pow_two_pow x y 1

private theorem add_fourth (x y : F) : (x + y)^4 = x^4 + y^4 := add_pow_two_pow x y 2

private theorem add_sixteenth (x y : F) : (x + y)^16 = x^16 + y^16 := add_pow_two_pow x y 4

private theorem root_pow_six : r ^ 6 = r + 1 := by
  have h : r ^ 6 + (r + 1) = 0 := by
    have h' : (X ^ 6 + (X + 1) : (ZMod 2)[X]).eval₂ (AdjoinRoot.of poly) r = 0 :=
      AdjoinRoot.eval₂_root poly
    simpa only [eval₂_add, eval₂_X_pow, eval₂_X, eval₂_one] using h'
  calc
    r ^ 6 = (r ^ 6 + (r + 1)) + (r + 1) := by rw [add_assoc, add_self_zero, add_zero]
    _ = r + 1 := by rw [h, zero_add]

private theorem root_pow_sixty_three : r ^ 63 = 1 := by
  have h8 : r^8 = r^3 + r^2 := by
    calc
      r^8 = r^6 * r^2 := by ring
      _ = r^3 + r^2 := by rw [root_pow_six]; ring
  have h16 : r^16 = r^4 + r + 1 := by
    calc
      r^16 = (r^8)^2 := by ring
      _ = (r^3)^2 + (r^2)^2 := by rw [h8, add_square]
      _ = r^6 + r^4 := by ring
      _ = r^4 + r + 1 := by rw [root_pow_six]; ring
  have h32 : r^32 = r^3 + 1 := by
    calc
      r^32 = (r^16)^2 := by ring
      _ = (r^4 + r)^2 + (1 : F)^2 := by rw [h16, add_square]
      _ = r^8 + r^2 + 1 := by rw [add_square]; ring
      _ = r^3 + 1 := by
        simp only [h8, add_assoc]
        rw [← add_assoc (r^2), add_self_zero, zero_add]
  have h64 : r^64 = r := by
    calc
      r^64 = (r^32)^2 := by ring
      _ = (r^3)^2 + (1 : F)^2 := by rw [h32, add_square]
      _ = r := by rw [show (r^3)^2 = r^6 by ring, root_pow_six, one_pow, add_assoc, add_self_zero, add_zero]
  have hu : (r^5 + 1) * r = 1 := by
    rw [add_mul, one_mul, ← pow_succ, root_pow_six, add_right_comm, add_self_zero, zero_add]
  calc
    r^63 = (r^5 + 1) * r * r^63 := by rw [hu, one_mul]
    _ = (r^5 + 1) * r ^ 64 := by ring
    _ = 1 := by rw [h64, hu]

private noncomputable def topCoeff : F →ₗ[ZMod 2] ZMod 2 :=
  (LinearMap.proj (5 : Fin 6)).comp coords.toLinearMap

/-- Bit $i$ records the coefficient of $r^5$ in $r^i$ for $0 \le i < 63$.
The coefficients start with $0,0,0,0,0,1$ and satisfy $t_{i+6} = t_{i+1} + t_i$. -/
private def topCoeffBit (n : ℕ) : Bool :=
  (0x7eacdda4e2f28c20 : BitVec 63).getLsbD (n % 63)

private def bitVal (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem bitVal_injective : Function.Injective bitVal := by
  decide

private theorem top_coeff_initial (i : Fin 6) : topCoeff (r ^ i.val) = bitVal (topCoeffBit i.val) := by
  have h := (AdjoinRoot.powerBasis' poly_monic).basis_eq_pow ((finCongr poly_degree).symm i)
  change (AdjoinRoot.powerBasis' poly_monic).basis ((finCongr poly_degree).symm i) =
    r ^ i.val at h
  change coords (r ^ i.val) 5 = _
  rw [← h]
  have h' : ∀ i : Fin 6, (if i = 5 then 1 else 0 : ZMod 2) = bitVal (topCoeffBit i.val) := by
    decide
  change (AdjoinRoot.powerBasisAux' poly_monic).equivFun
    (AdjoinRoot.powerBasisAux' poly_monic ((finCongr poly_degree).symm i))
    ((finCongr poly_degree).symm 5) = _
  rw [Module.Basis.equivFun_apply, Module.Basis.repr_self, Finsupp.single_apply]
  simpa only [Equiv.apply_eq_iff_eq, eq_comm] using h' i

private theorem top_coeff_recurrence (n : ℕ) :
    bitVal (topCoeffBit (n + 6)) = bitVal (topCoeffBit (n + 1)) + bitVal (topCoeffBit n) := by
  have h : ∀ i : Fin 63,
      bitVal (topCoeffBit (i.val + 6)) = bitVal (topCoeffBit (i.val + 1)) + bitVal (topCoeffBit i.val) := by
    decide
  simpa only [topCoeffBit, Nat.mod_add_mod, Nat.mod_mod] using h ⟨n % 63, Nat.mod_lt _ (by decide)⟩

private theorem top_coeff_pow (n : ℕ) : topCoeff (r ^ n) = bitVal (topCoeffBit n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 6
    · exact top_coeff_initial ⟨n, hn⟩
    · let m := n - 6
      have hm : n = m + 6 := by dsimp [m]; omega
      rw [hm, top_coeff_recurrence, pow_add, root_pow_six, mul_add, mul_one, map_add, ← pow_succ,
        ih (m + 1) (by omega), ih m (by omega)]

private theorem root_order : orderOf r = 63 := by
  have hd : orderOf r ∣ 63 := orderOf_dvd_iff_pow_eq_one.mpr root_pow_sixty_three
  have h21 : r ^ 21 ≠ 1 := by
    intro he
    have h := top_coeff_pow 21
    rw [he, ← pow_zero r, top_coeff_pow] at h
    exact (by decide : bitVal (topCoeffBit 0) ≠ bitVal (topCoeffBit 21)) h
  have h9 : r ^ 9 ≠ 1 := by
    intro he
    have h : r ^ 14 = r ^ 5 := by rw [show (14 : ℕ) = 5 + 9 by decide, pow_add, he, mul_one]
    have ht := congrArg topCoeff h
    rw [top_coeff_pow, top_coeff_pow] at ht
    exact (by decide : bitVal (topCoeffBit 14) ≠ bitVal (topCoeffBit 5)) ht
  have divisors : ∀ d : Fin 64, d.val ∣ 63 → d.val ∣ 9 ∨ d.val ∣ 21 ∨ d.val = 63 := by
    decide
  rcases divisors ⟨orderOf r, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd with h | h | h
  · exact (h9 (orderOf_dvd_iff_pow_eq_one.mp h)).elim
  · exact (h21 (orderOf_dvd_iff_pow_eq_one.mp h)).elim
  · exact h

private noncomputable def rUnit : Fˣ where
  val := r
  inv := r^62
  val_inv := by rw [mul_comm, ← pow_succ]; exact root_pow_sixty_three
  inv_val := by rw [← pow_succ]; exact root_pow_sixty_three

private theorem root_is_unit : IsUnit r := ⟨rUnit, rfl⟩

private theorem eq_power_of_ne_zero (x : F) (hx : x ≠ 0) : ∃ i : Fin 63, x = r ^ i.val := by
  let enum : Option (Fin 63) → F := fun x => x.elim 0 (fun i => r^i.val)
  have he : Function.Injective enum := by
    intro i j h
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact ((root_is_unit.pow j.val).ne_zero h.symm).elim
    | some i =>
      cases j with
      | none => exact ((root_is_unit.pow i.val).ne_zero h).elim
      | some j =>
        have hi : i.val < orderOf r := by rw [root_order]; exact i.isLt
        have hj : j.val < orderOf r := by rw [root_order]; exact j.isLt
        exact congrArg some (Fin.ext (pow_injOn_Iio_orderOf hi hj h))
  have hs : Function.Surjective enum :=
    (Nat.bijective_iff_injective_and_card enum).mpr ⟨he, by rw [field_card, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]⟩ |>.2
  obtain ⟨i, hi⟩ := hs x
  cases i with
  | none => exact (hx hi.symm).elim
  | some i => exact ⟨i, hi.symm⟩


private theorem isUnit_of_ne_zero (x : F) (hx : x ≠ 0) : IsUnit x := by
  obtain ⟨i, rfl⟩ := eq_power_of_ne_zero x hx
  exact root_is_unit.pow i.val

private theorem unit_pow_sixty_three (u : Fˣ) : u ^ 63 = 1 := by
  obtain ⟨i, hi⟩ := eq_power_of_ne_zero (u : F) u.ne_zero
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, hi, pow_right_comm, root_pow_sixty_three, one_pow, Units.val_one]

private theorem root_pow_four_ne : r ^ 4 ≠ r := by
  intro h
  have h' : r ^ 4 = r ^ 1 := by simpa only [pow_one] using h
  have h41 := pow_injOn_Iio_orderOf (x := r)
    (show 4 < orderOf r by rw [root_order]; decide)
    (show 1 < orderOf r by rw [root_order]; decide) h'
  exact (by decide : (4 : ℕ) ≠ 1) h41

private structure Suzuki where
  x : F
  y : F

private theorem Suzuki.eq_of_coords {g h : Suzuki} (hx : g.x = h.x) (hy : g.y = h.y) :
    g = h := by cases g; cases h; congr

private noncomputable instance : Group Suzuki where
  one := ⟨0, 0⟩
  mul g h := ⟨g.x + h.x, g.y + h.y + g.x * h.x^4⟩
  inv g := ⟨g.x, g.y + g.x * g.x^4⟩
  mul_assoc g h j := by
    apply Suzuki.eq_of_coords
    · exact add_assoc g.x h.x j.x
    · change (g.y + h.y + g.x * h.x^4) + j.y + (g.x + h.x) * j.x^4 =
        g.y + (h.y + j.y + h.x * j.x^4) + g.x * (h.x + j.x)^4
      rw [add_fourth]
      ring
  one_mul g := by
    apply Suzuki.eq_of_coords
    · exact zero_add g.x
    · change 0 + g.y + 0 * g.x^4 = g.y
      simp
  mul_one g := by
    apply Suzuki.eq_of_coords
    · exact add_zero g.x
    · change g.y + 0 + g.x * 0^4 = g.y
      simp
  inv_mul_cancel g := by
    apply Suzuki.eq_of_coords
    · exact add_self_zero g.x
    · change g.y + g.x * g.x^4 + g.y + g.x * g.x^4 = 0
      rw [add_right_comm g.y, add_self_zero, zero_add, add_self_zero]

private theorem suzuki_mul_x (g h : Suzuki) : (g * h).x = g.x + h.x := rfl
private theorem suzuki_mul_y (g h : Suzuki) : (g * h).y = g.y + h.y + g.x * h.x^4 := rfl

private theorem suzuki_comm_iff (g h : Suzuki) :
    g * h = h * g ↔ g.x * h.x^4 = h.x * g.x^4 := by
  constructor
  · intro hm
    exact add_left_cancel (by
      simpa only [suzuki_mul_y, add_comm h.y g.y] using congrArg Suzuki.y hm)
  · intro hc
    exact Suzuki.eq_of_coords (add_comm _ _) (by simp only [suzuki_mul_y, hc, add_comm h.y g.y])

private theorem suzuki_center_iff (g : Suzuki) : g ∈ Subgroup.center Suzuki ↔ g.x = 0 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    by_contra hn
    have h1 := (suzuki_comm_iff ⟨1, 0⟩ g).mp (h ⟨1, 0⟩)
    change 1 * g.x ^ 4 = g.x * 1 ^ 4 at h1
    simp only [one_mul, one_pow, mul_one] at h1
    have hr := (suzuki_comm_iff ⟨r, 0⟩ g).mp (h ⟨r, 0⟩)
    change r * g.x ^ 4 = g.x * r ^ 4 at hr
    rw [h1, mul_comm g.x] at hr
    exact root_pow_four_ne (((isUnit_of_ne_zero _ hn).mul_left_inj.mp hr).symm)
  · intro hx h
    apply (suzuki_comm_iff _ _).mpr
    simp [hx]

private def suzukiEquiv : Suzuki ≃ F × F where
  toFun g := (g.x, g.y)
  invFun v := ⟨v.1, v.2⟩
  left_inv := by intro g; cases g; rfl
  right_inv := by intro v; cases v; rfl

private instance : Finite Suzuki := Finite.of_injective suzukiEquiv suzukiEquiv.injective

private theorem suzuki_card : Nat.card Suzuki = 2 ^ 12 := by
  rw [Nat.card_congr suzukiEquiv, Nat.card_prod, field_card]
  decide

private noncomputable def suzukiCenterEquiv : Subgroup.center Suzuki ≃ F where
  toFun g := g.val.y
  invFun y := ⟨⟨0, y⟩, (suzuki_center_iff _).mpr rfl⟩
  left_inv g := Subtype.ext (Suzuki.eq_of_coords ((suzuki_center_iff _).mp g.property).symm rfl)
  right_inv _ := rfl

private theorem suzuki_sq_x (g : Suzuki) : (g * g).x = 0 := add_self_zero g.x

private theorem suzuki_sq_y (g : Suzuki) : (g * g).y = g.x^5 := by
  rw [suzuki_mul_y, add_self_zero, zero_add]
  ring

private theorem suzuki_sq_one_iff (g : Suzuki) : g * g = 1 ↔ g.x = 0 := by
  constructor
  · intro h
    have hh := congrArg Suzuki.y h
    change (g * g).y = 0 at hh
    rw [suzuki_sq_y] at hh
    by_contra hx
    exact ((isUnit_of_ne_zero _ hx).pow 5).ne_zero hh
  · intro h
    exact Suzuki.eq_of_coords (suzuki_sq_x g) (by simp [suzuki_sq_y, h]; rfl)

private theorem involution_iff (g : Suzuki) : orderOf g = 2 ↔ g.x = 0 ∧ g.y ≠ 0 := by
  rw [orderOf_eq_prime_iff, pow_two, suzuki_sq_one_iff]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun hy => h (Suzuki.eq_of_coords hx hy)⟩
  · rintro ⟨hx, hy⟩
    exact ⟨hx, fun h => hy (congrArg Suzuki.y h)⟩

private noncomputable def scale (u : Fˣ) (g : Suzuki) : Suzuki :=
  ⟨(u : F) * g.x, (u : F)^5 * g.y⟩

private theorem scale_one (g : Suzuki) : scale 1 g = g := by
  apply Suzuki.eq_of_coords <;> simp [scale]

private theorem scale_comp (u v : Fˣ) (g : Suzuki) : scale u (scale v g) = scale (u * v) g := by
  apply Suzuki.eq_of_coords <;> simp [scale, mul_pow, mul_assoc]

private noncomputable def scalarAut : Fˣ →* MulAut Suzuki where
  toFun u :=
    { toFun := scale u
      invFun := scale u⁻¹
      left_inv g := by rw [scale_comp, inv_mul_cancel, scale_one]
      right_inv g := by rw [scale_comp, mul_inv_cancel, scale_one]
      map_mul' g h := by
        apply Suzuki.eq_of_coords
        · change (u : F) * (g.x + h.x) = (u : F) * g.x + (u : F) * h.x
          exact mul_add _ _ _
        · change (u : F)^5 * (g.y + h.y + g.x * h.x^4) =
            (u : F)^5 * g.y + (u : F)^5 * h.y + ((u : F) * g.x) * ((u : F) * h.x)^4
          ring }
  map_one' := MulEquiv.ext scale_one
  map_mul' u v := MulEquiv.ext (fun g => (scale_comp u v g).symm)

private theorem scalarAut_trans (g h : Suzuki) (hg : orderOf g = 2) (hh : orderOf h = 2) :
    ∃ f : scalarAut.range, (f : MulAut Suzuki) g = h := by
  obtain ⟨gx, gy⟩ := (involution_iff g).mp hg
  obtain ⟨hx, hy⟩ := (involution_iff h).mp hh
  obtain ⟨i, hi⟩ := eq_power_of_ne_zero g.y gy
  obtain ⟨j, hj⟩ := eq_power_of_ne_zero h.y hy
  let v : Fˣ := rUnit ^ j.val * (rUnit ^ i.val)⁻¹
  let u := v^38
  have hv : u^5 = v := by
    dsimp only [u]
    rw [← pow_mul]
    change v ^ 190 = v
    rw [show (190 : ℕ) = 63 * 3 + 1 by decide, pow_add, pow_mul, unit_pow_sixty_three, one_pow, one_mul, pow_one]
  refine ⟨⟨scalarAut u, ⟨u, rfl⟩⟩, Suzuki.eq_of_coords ?_ ?_⟩
  · change (u : F) * g.x = h.x
    rw [gx, hx, mul_zero]
  · change (u : F)^5 * g.y = h.y
    rw [← Units.val_pow_eq_pow_val, hv, hi, hj]
    rw [← show ↑(rUnit ^ i.val) = r ^ i.val from Units.val_pow_eq_pow_val _ _,
      ← show ↑(rUnit ^ j.val) = r ^ j.val from Units.val_pow_eq_pow_val _ _, ← Units.val_mul]
    exact congrArg Units.val (inv_mul_cancel_right (rUnit ^ j.val) (rUnit ^ i.val))

private noncomputable def cocycle (k : ℕ) (g h : Suzuki) : ZMod 2 :=
  topCoeff (r^k * (g.y * h.x^16 + g.x * h.y^4))

private theorem cocycle_one_left (k : ℕ) (g : Suzuki) : cocycle k 1 g = 0 := by
  change topCoeff (r^k * (0 * g.x^16 + 0 * g.y^4)) = 0
  simp

private theorem cocycle_one_right (k : ℕ) (g : Suzuki) : cocycle k g 1 = 0 := by
  change topCoeff (r^k * (g.y * 0^16 + g.x * 0^4)) = 0
  simp

private theorem cocycle_assoc (k : ℕ) (g h j : Suzuki) :
    cocycle k g h + cocycle k (g * h) j = cocycle k h j + cocycle k g (h * j) := by
  simp only [cocycle, ← map_add, suzuki_mul_x, suzuki_mul_y, add_fourth, add_sixteenth, mul_pow]
  apply congrArg topCoeff
  ring

private structure Extension (k : ℕ) where
  base : Suzuki
  bit : ZMod 2

private theorem Extension.eq_of_coords {k : ℕ} {a b : Extension k}
    (hbase : a.base = b.base) (hbit : a.bit = b.bit) : a = b := by
  cases a; cases b; congr

private noncomputable instance (k : ℕ) : Group (Extension k) where
  one := ⟨1, 0⟩
  mul a b := ⟨a.base * b.base, a.bit + b.bit + cocycle k a.base b.base⟩
  inv a := ⟨a.base⁻¹, a.bit + cocycle k a.base⁻¹ a.base⟩
  mul_assoc a b c := by
    apply Extension.eq_of_coords
    · exact mul_assoc a.base b.base c.base
    · change (a.bit + b.bit + cocycle k a.base b.base) + c.bit + cocycle k (a.base * b.base) c.base =
        a.bit + (b.bit + c.bit + cocycle k b.base c.base) + cocycle k a.base (b.base * c.base)
      calc
        _ = a.bit + b.bit + c.bit + (cocycle k a.base b.base + cocycle k (a.base * b.base) c.base) := by
          abel
        _ = _ := by rw [cocycle_assoc]; abel
  one_mul a := by
    apply Extension.eq_of_coords
    · exact one_mul a.base
    · change 0 + a.bit + cocycle k 1 a.base = a.bit
      simp [cocycle_one_left]
  mul_one a := by
    apply Extension.eq_of_coords
    · exact mul_one a.base
    · change a.bit + 0 + cocycle k a.base 1 = a.bit
      simp [cocycle_one_right]
  inv_mul_cancel a := by
    apply Extension.eq_of_coords
    · exact inv_mul_cancel a.base
    · change a.bit + cocycle k a.base⁻¹ a.base + a.bit + cocycle k a.base⁻¹ a.base = 0
      rw [add_right_comm a.bit, add_self_zero, zero_add, add_self_zero]

private def extensionEquiv (k : ℕ) : Extension k ≃ Suzuki × ZMod 2 where
  toFun a := (a.base, a.bit)
  invFun v := ⟨v.1, v.2⟩
  left_inv := by intro a; cases a; rfl
  right_inv := by intro v; cases v; rfl

private instance (k : ℕ) : Finite (Extension k) :=
  Finite.of_injective (extensionEquiv k) (extensionEquiv k).injective

private theorem extension_card (k : ℕ) : Nat.card (Extension k) = 2 ^ 13 := by
  rw [Nat.card_congr (extensionEquiv k), Nat.card_prod, suzuki_card, Nat.card_zmod]
  decide

private noncomputable def projection (k : ℕ) : Extension k →* Suzuki where
  toFun a := a.base
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem projection_surjective (k : ℕ) : Function.Surjective (projection k) :=
  fun g => ⟨⟨g, 0⟩, rfl⟩

private def PairingNonzero (k : ℕ) (x y : F) : Prop :=
  topCoeff (r^k * (y * x^16)) ≠ topCoeff (r^k * (x * y^4))

private def ExponentsPair (k i j : ℕ) : Prop :=
  topCoeffBit (k + j + 16 * i) ≠ topCoeffBit (k + i + 4 * j)

private instance (k i j : ℕ) : Decidable (ExponentsPair k i j) :=
  inferInstanceAs (Decidable (_ ≠ _ : Prop))

private theorem pairing_powers (k i j : ℕ) :
    PairingNonzero k (r^i) (r^j) ↔ ExponentsPair k i j := by
  unfold PairingNonzero ExponentsPair
  simp only [← pow_mul, ← pow_add, top_coeff_pow, ne_eq, bitVal_injective.eq_iff]
  rw [mul_comm i, mul_comm j, ← add_assoc, ← add_assoc]

private theorem extension_not_comm (k : ℕ) (g h : Extension k) (hx : h.base.x = 0) :
    g * h ≠ h * g ↔ PairingNonzero k g.base.x h.base.y := by
  apply not_congr
  have hb : (g * h).base = (h * g).base :=
    (suzuki_comm_iff g.base h.base).mpr (by simp [hx])
  have he : g * h = h * g ↔ (h * g).bit = (g * h).bit :=
    ⟨fun h => (congrArg Extension.bit h).symm, fun h => Extension.eq_of_coords hb h.symm⟩
  rw [he]
  change h.bit + g.bit + cocycle k h.base g.base = g.bit + h.bit + cocycle k g.base h.base ↔ _
  rw [add_comm h.bit, add_right_inj]
  simp [cocycle, hx]

/-- Each nonzero second coordinate pairs nontrivially with some first coordinate. -/
private theorem pairing_nonzero_on_right :
    (∀ j : Fin 63, ∃ i : Fin 63, ExponentsPair 1 i j) ∧
    (∀ j : Fin 63, ∃ i : Fin 63, ExponentsPair 7 i j) := by
  decide +kernel

private theorem extension_center_iff (k : ℕ)
    (hk : ∀ j : Fin 63, ∃ i : Fin 63, ExponentsPair k i j) (g : Extension k) :
    g ∈ Subgroup.center (Extension k) ↔ g.base = 1 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    have hg : g.base ∈ Subgroup.center Suzuki := Subgroup.mem_center_iff.mpr fun w =>
      congrArg Extension.base (h ⟨w, 0⟩)
    have hx := (suzuki_center_iff _).mp hg
    apply Suzuki.eq_of_coords hx
    by_contra hy
    obtain ⟨j, hj⟩ := eq_power_of_ne_zero _ hy
    obtain ⟨i, hi⟩ := hk j
    let w : Extension k := ⟨⟨r^i.val, 0⟩, 0⟩
    have hn : PairingNonzero k w.base.x g.base.y := by
      change PairingNonzero k (r^i.val) g.base.y
      rw [hj, pairing_powers]
      exact hi
    exact ((extension_not_comm k w g hx).mpr hn) (h w)
  · intro h w
    have hx : g.base.x = 0 := congrArg Suzuki.x h
    by_contra hn
    have ht := (extension_not_comm k w g hx).mp hn
    simp [PairingNonzero, h, show (1 : Suzuki).y = 0 from rfl] at ht

private noncomputable def extensionCenterEquiv (k : ℕ) (hk : ∀ j : Fin 63, ∃ i : Fin 63, ExponentsPair k i j) :
    Subgroup.center (Extension k) ≃ ZMod 2 where
  toFun g := g.val.bit
  invFun z := ⟨⟨1, z⟩, (extension_center_iff k hk _).mpr rfl⟩
  left_inv g := Subtype.ext (Extension.eq_of_coords ((extension_center_iff k hk _).mp g.property).symm rfl)
  right_inv _ := rfl

private theorem extension_center_card (k : ℕ) (hk : ∀ j : Fin 63, ∃ i : Fin 63, ExponentsPair k i j) :
    Nat.card (Subgroup.center (Extension k)) = 2 := by
  rw [Nat.card_congr (extensionCenterEquiv k hk), Nat.card_zmod]

private noncomputable def extensionQuotientEquiv (k : ℕ)
    (hk : ∀ j : Fin 63, ∃ i : Fin 63, ExponentsPair k i j) :
    (Extension k ⧸ Subgroup.center (Extension k)) ≃* Suzuki := by
  have h : Subgroup.center (Extension k) = (projection k).ker := by
    ext x
    rw [MonoidHom.mem_ker, extension_center_iff k hk]
    rfl
  exact (QuotientGroup.quotientMulEquivOfEq h).trans
    (QuotientGroup.quotientKerEquivOfSurjective (projection k) (projection_surjective k))

private theorem extension_sq_one_iff (k : ℕ) (g : Extension k) : g * g = 1 ↔ g.base.x = 0 := by
  constructor
  · intro h
    exact (suzuki_sq_one_iff _).mp (congrArg Extension.base h)
  · intro hx
    apply Extension.eq_of_coords ((suzuki_sq_one_iff _).mpr hx)
    change g.bit + g.bit + cocycle k g.base g.base = 0
    simp [cocycle, hx, add_self_zero]

/-- Two elements are adjacent when each fails to commute with the square of the other. -/
private def SquareAdjacent {H : Type*} [Group H] (a b : H) : Prop :=
  a * (b * b) ≠ (b * b) * a ∧ b * (a * a) ≠ (a * a) * b

private def CommonNeighbors (H : Type*) [Group H] : Prop :=
  ∀ a b : H, a * a ≠ 1 → b * b ≠ 1 → ∃ z, SquareAdjacent a z ∧ SquareAdjacent b z

private theorem adjacency_map_iff {A B : Type*} [Group A] [Group B] (f : A ≃* B) (a b : A) :
    SquareAdjacent (f a) (f b) ↔ SquareAdjacent a b := by
  simp only [SquareAdjacent, ← map_mul, ne_eq, f.injective.eq_iff]

private theorem commonNeighbors_of_equiv {A B : Type*} [Group A] [Group B] (f : A ≃* B)
    (h : CommonNeighbors B) : CommonNeighbors A := by
  intro a b ha hb
  have preserve (x : A) : f x * f x ≠ 1 ↔ x * x ≠ 1 := by
    rw [← map_mul, ← f.map_one]
    exact not_congr f.injective.eq_iff
  obtain ⟨z, haz, hbz⟩ := h (f a) (f b) ((preserve _).mpr ha) ((preserve _).mpr hb)
  obtain ⟨w, rfl⟩ := f.surjective z
  exact ⟨w, (adjacency_map_iff f _ _).mp haz, (adjacency_map_iff f _ _).mp hbz⟩

private theorem extension_adj (k : ℕ) (a b : Extension k) :
    SquareAdjacent a b ↔ PairingNonzero k a.base.x (b.base.x^5) ∧
      PairingNonzero k b.base.x (a.base.x^5) := by
  unfold SquareAdjacent
  rw [extension_not_comm k a (b * b) (suzuki_sq_x b.base),
    extension_not_comm k b (a * a) (suzuki_sq_x a.base)]
  change (PairingNonzero k a.base.x (b.base * b.base).y ∧
    PairingNonzero k b.base.x (a.base * a.base).y) ↔ _
  rw [suzuki_sq_y, suzuki_sq_y]

private def ExponentsAdjacent (k i j : ℕ) : Prop :=
  ExponentsPair k i (5 * j) ∧ ExponentsPair k j (5 * i)

private instance (k i j : ℕ) : Decidable (ExponentsAdjacent k i j) :=
  inferInstanceAs (Decidable (_ ∧ _))

private theorem adjacency_powers (k i j : ℕ) (a b : Extension k)
    (ha : a.base.x = r^i) (hb : b.base.x = r^j) :
    SquareAdjacent a b ↔ ExponentsAdjacent k i j := by
  have h (m : ℕ) : (r^m)^5 = r^(5*m) := by rw [← pow_mul, mul_comm m]
  rw [extension_adj, ha, hb]
  simp only [h, pairing_powers, ExponentsAdjacent]

private theorem no_common_neighbor : ∀ z : Fin 63,
    ¬ (ExponentsAdjacent 1 0 z ∧ ExponentsAdjacent 1 20 z) := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem exists_common_neighbor : ∀ x y : Fin 63,
    ∃ z : Fin 63, ExponentsAdjacent 7 x z ∧ ExponentsAdjacent 7 y z := by
  decide +kernel

private noncomputable def liftPower (k i : ℕ) : Extension k := ⟨⟨r^i, 0⟩, 0⟩

private theorem liftPower_sq_ne_one (k i : ℕ) : liftPower k i * liftPower k i ≠ 1 :=
  fun h => (root_is_unit.pow i).ne_zero ((extension_sq_one_iff k _).mp h)

private theorem p_lacks_common_neighbors : ¬ CommonNeighbors (Extension 1) := by
  intro h
  obtain ⟨z, h0, h20⟩ := h (liftPower 1 0) (liftPower 1 20)
    (liftPower_sq_ne_one _ _) (liftPower_sq_ne_one _ _)
  have hz : z.base.x ≠ 0 := by
    intro hz
    have H := ((extension_adj 1 _ _).mp h0).2
    simp [PairingNonzero, hz] at H
  obtain ⟨j, hj⟩ := eq_power_of_ne_zero _ hz
  exact no_common_neighbor j ⟨(adjacency_powers 1 0 j _ _ rfl hj).mp h0,
    (adjacency_powers 1 20 j _ _ rfl hj).mp h20⟩

private theorem q_has_common_neighbors : CommonNeighbors (Extension 7) := by
  intro x y hx hy
  obtain ⟨i, hi⟩ := eq_power_of_ne_zero _ (hx ∘ (extension_sq_one_iff 7 x).mpr)
  obtain ⟨j, hj⟩ := eq_power_of_ne_zero _ (hy ∘ (extension_sq_one_iff 7 y).mpr)
  obtain ⟨k, hk₁, hk₂⟩ := exists_common_neighbor i j
  exact ⟨liftPower 7 k, (adjacency_powers 7 i k _ _ hi rfl).mpr hk₁,
    (adjacency_powers 7 j k _ _ hj rfl).mpr hk₂⟩

private theorem suzuki_typeA : OMA.S_mo_298623.SuzukiTypeA Suzuki := by
  refine ⟨IsPGroup.of_card suzuki_card, ?_, ?_,
    ⟨scalarAut.range, Group.isSolvable_of_surjective scalarAut.rangeRestrict_surjective,
      scalarAut_trans⟩, ?_⟩
  · refine ⟨⟨1, 0⟩, ⟨r, 0⟩, ?_⟩
    intro h
    have hc := (suzuki_comm_iff _ _).mp h
    change 1 * r ^ 4 = r * 1 ^ 4 at hc
    exact root_pow_four_ne (by simpa only [one_mul, one_pow, mul_one] using hc)
  · have hr : r ≠ 1 := by
      intro h
      exact root_pow_four_ne (by simp [h])
    refine ⟨⟨0, 1⟩, ⟨0, r⟩, fun h => hr (congrArg Suzuki.y h).symm,
      (involution_iff _).mpr ⟨rfl, one_ne_zero⟩, (involution_iff _).mpr ⟨rfl, root_is_unit.ne_zero⟩⟩
  · rw [suzuki_card, Nat.card_congr suzukiCenterEquiv, field_card]
    decide

end SuzukiCounterexample

open SuzukiCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298623.main) := by
  intro h
  obtain ⟨f⟩ := h Suzuki (Extension 1) (Extension 7) suzuki_typeA
    (IsPGroup.of_card (extension_card 1)) (IsPGroup.of_card (extension_card 7))
    (extension_center_card 1 pairing_nonzero_on_right.1) (extension_center_card 7 pairing_nonzero_on_right.2)
    ⟨extensionQuotientEquiv 1 pairing_nonzero_on_right.1⟩ ⟨extensionQuotientEquiv 7 pairing_nonzero_on_right.2⟩
  exact p_lacks_common_neighbors (commonNeighbors_of_equiv f q_has_common_neighbors)
