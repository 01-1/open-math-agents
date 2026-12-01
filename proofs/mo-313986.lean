import OMAStatements.S_mo_313986

-- Problem: derived length from the degrees of the monomial irreducible characters (MathOverflow 313986)
-- Upstream: statements/mo-313986.lean (declaration OMA.S_mo_313986.main)
-- Counterexample: SL(2,3), written as a multiplication table on Fin 24 (the quaternion group is
-- the first 8 elements, the centre the first 2). Its monomial irreducible characters have degrees
-- 1 and 3 only, and its derived length is 3.

namespace OMA.P313986

open OMA.S_mo_313986

def mulTab : List (List Nat) := [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 17, 16, 19, 18, 21, 20, 23, 22],
  [2, 3, 1, 0, 6, 7, 5, 4, 10, 11, 9, 8, 14, 15, 13, 12, 18, 19, 17, 16, 22, 23, 21, 20],
  [3, 2, 0, 1, 7, 6, 4, 5, 11, 10, 8, 9, 15, 14, 12, 13, 19, 18, 16, 17, 23, 22, 20, 21],
  [4, 5, 7, 6, 1, 0, 2, 3, 12, 13, 15, 14, 9, 8, 10, 11, 20, 21, 23, 22, 17, 16, 18, 19],
  [5, 4, 6, 7, 0, 1, 3, 2, 13, 12, 14, 15, 8, 9, 11, 10, 21, 20, 22, 23, 16, 17, 19, 18],
  [6, 7, 4, 5, 3, 2, 1, 0, 14, 15, 12, 13, 11, 10, 9, 8, 22, 23, 20, 21, 19, 18, 17, 16],
  [7, 6, 5, 4, 2, 3, 0, 1, 15, 14, 13, 12, 10, 11, 8, 9, 23, 22, 21, 20, 18, 19, 16, 17],
  [8, 9, 12, 13, 14, 15, 10, 11, 16, 17, 20, 21, 22, 23, 18, 19, 0, 1, 4, 5, 6, 7, 2, 3],
  [9, 8, 13, 12, 15, 14, 11, 10, 17, 16, 21, 20, 23, 22, 19, 18, 1, 0, 5, 4, 7, 6, 3, 2],
  [10, 11, 14, 15, 13, 12, 9, 8, 18, 19, 22, 23, 21, 20, 17, 16, 2, 3, 6, 7, 5, 4, 1, 0],
  [11, 10, 15, 14, 12, 13, 8, 9, 19, 18, 23, 22, 20, 21, 16, 17, 3, 2, 7, 6, 4, 5, 0, 1],
  [12, 13, 9, 8, 10, 11, 15, 14, 20, 21, 17, 16, 18, 19, 23, 22, 4, 5, 1, 0, 2, 3, 7, 6],
  [13, 12, 8, 9, 11, 10, 14, 15, 21, 20, 16, 17, 19, 18, 22, 23, 5, 4, 0, 1, 3, 2, 6, 7],
  [14, 15, 11, 10, 9, 8, 12, 13, 22, 23, 19, 18, 17, 16, 20, 21, 6, 7, 3, 2, 1, 0, 4, 5],
  [15, 14, 10, 11, 8, 9, 13, 12, 23, 22, 18, 19, 16, 17, 21, 20, 7, 6, 2, 3, 0, 1, 5, 4],
  [16, 17, 22, 23, 18, 19, 20, 21, 0, 1, 6, 7, 2, 3, 4, 5, 8, 9, 14, 15, 10, 11, 12, 13],
  [17, 16, 23, 22, 19, 18, 21, 20, 1, 0, 7, 6, 3, 2, 5, 4, 9, 8, 15, 14, 11, 10, 13, 12],
  [18, 19, 21, 20, 17, 16, 22, 23, 2, 3, 5, 4, 1, 0, 6, 7, 10, 11, 13, 12, 9, 8, 14, 15],
  [19, 18, 20, 21, 16, 17, 23, 22, 3, 2, 4, 5, 0, 1, 7, 6, 11, 10, 12, 13, 8, 9, 15, 14],
  [20, 21, 18, 19, 23, 22, 17, 16, 4, 5, 2, 3, 7, 6, 1, 0, 12, 13, 10, 11, 15, 14, 9, 8],
  [21, 20, 19, 18, 22, 23, 16, 17, 5, 4, 3, 2, 6, 7, 0, 1, 13, 12, 11, 10, 14, 15, 8, 9],
  [22, 23, 17, 16, 20, 21, 19, 18, 6, 7, 1, 0, 4, 5, 3, 2, 14, 15, 9, 8, 12, 13, 11, 10],
  [23, 22, 16, 17, 21, 20, 18, 19, 7, 6, 0, 1, 5, 4, 2, 3, 15, 14, 8, 9, 13, 12, 10, 11]]

def invTab : List Nat := [0, 1, 3, 2, 5, 4, 7, 6, 16, 17, 23, 22, 19, 18, 21, 20, 8, 9, 13, 12, 15, 14, 11, 10]

def repTab : List (List Int) := [
  [1, 0, 0, 0, 1, 0, 0, 0, 1],
  [1, 0, 0, 0, 1, 0, 0, 0, 1],
  [1, 0, 0, 0, -1, 0, 0, 0, -1],
  [1, 0, 0, 0, -1, 0, 0, 0, -1],
  [-1, 0, 0, 0, 1, 0, 0, 0, -1],
  [-1, 0, 0, 0, 1, 0, 0, 0, -1],
  [-1, 0, 0, 0, -1, 0, 0, 0, 1],
  [-1, 0, 0, 0, -1, 0, 0, 0, 1],
  [0, 0, 1, 1, 0, 0, 0, 1, 0],
  [0, 0, 1, 1, 0, 0, 0, 1, 0],
  [0, 0, 1, -1, 0, 0, 0, -1, 0],
  [0, 0, 1, -1, 0, 0, 0, -1, 0],
  [0, 0, -1, 1, 0, 0, 0, -1, 0],
  [0, 0, -1, 1, 0, 0, 0, -1, 0],
  [0, 0, -1, -1, 0, 0, 0, 1, 0],
  [0, 0, -1, -1, 0, 0, 0, 1, 0],
  [0, 1, 0, 0, 0, 1, 1, 0, 0],
  [0, 1, 0, 0, 0, 1, 1, 0, 0],
  [0, 1, 0, 0, 0, -1, -1, 0, 0],
  [0, 1, 0, 0, 0, -1, -1, 0, 0],
  [0, -1, 0, 0, 0, 1, -1, 0, 0],
  [0, -1, 0, 0, 0, 1, -1, 0, 0],
  [0, -1, 0, 0, 0, -1, 1, 0, 0],
  [0, -1, 0, 0, 0, -1, 1, 0, 0]]

def waTab : List (List Nat) := [
  [3, 13, 23],
  [19, 5, 15],
  [11, 21, 7]]

def wbTab : List (List Nat) := [
  [1, 9, 17],
  [17, 1, 9],
  [9, 17, 1]]

/-! ## Generic facts about `indChar` on a finite group -/

theorem irr_of {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (ρ : Representation ℂ G V)
    (h : ∀ W : Submodule ℂ V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤) :
    ρ.IsIrreducible := by
  have : Nontrivial (Subrepresentation ρ) := by
    refine ⟨⊥, ⊤, fun e => ?_⟩
    have e' : (⊥ : Submodule ℂ V) = ⊤ := congrArg Subrepresentation.toSubmodule e
    exact bot_ne_top e'
  refine ⟨fun W => ?_⟩
  rcases h W.toSubmodule (fun g v hv => W.apply_mem_toSubmodule g hv) with h1 | h1
  · left; exact Subrepresentation.toSubmodule_injective h1
  · right; exact Subrepresentation.toSubmodule_injective h1

section generic

variable {G : Type} [Group G] [Fintype G]

open scoped Classical in
/-- `ψ` extended by zero outside `H`. -/
noncomputable def ext0 (H : Subgroup G) (ψ : H →* ℂˣ) (t : G) : ℂ :=
  if h : t ∈ H then ((ψ ⟨t, h⟩ : ℂˣ) : ℂ) else 0

theorem indChar_eq (H : Subgroup G) (ψ : H →* ℂˣ) (g : G) :
    indChar H ψ g = (Nat.card H : ℂ)⁻¹ * ∑ x : G, ext0 H ψ (x⁻¹ * g * x) := by
  unfold indChar ext0
  rw [finsum_eq_sum_of_fintype]

theorem norm_psi (H : Subgroup G) (ψ : H →* ℂˣ) (h : H) : ‖((ψ h : ℂˣ) : ℂ)‖ = 1 := by
  apply Complex.norm_eq_one_of_pow_eq_one (n := Nat.card H) _ Nat.card_pos.ne'
  rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]

theorem inv_eq_conj_of_norm {z : ℂ} (h : ‖z‖ = 1) : z⁻¹ = (starRingEnd ℂ) z := by
  have hn : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, h, one_pow]
  rw [Complex.inv_def, hn]; simp

theorem ext0_inv (H : Subgroup G) (ψ : H →* ℂˣ) (t : G) :
    ext0 H ψ t⁻¹ = (starRingEnd ℂ) (ext0 H ψ t) := by
  unfold ext0
  by_cases h : t ∈ H
  · have h' : t⁻¹ ∈ H := H.inv_mem h
    rw [dif_pos h, dif_pos h']
    have e : (⟨t⁻¹, h'⟩ : H) = (⟨t, h⟩ : H)⁻¹ := rfl
    rw [e, map_inv, Units.val_inv_eq_inv_val, inv_eq_conj_of_norm (norm_psi H ψ _)]
  · have h' : t⁻¹ ∉ H := fun k => h (by simpa using H.inv_mem k)
    rw [dif_neg h, dif_neg h', map_zero]

theorem indChar_inv (H : Subgroup G) (ψ : H →* ℂˣ) (g : G) :
    indChar H ψ g⁻¹ = (starRingEnd ℂ) (indChar H ψ g) := by
  rw [indChar_eq, indChar_eq, map_mul, map_inv₀, Complex.conj_natCast, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [← ext0_inv]
  congr 1
  group

theorem indChar_one (H : Subgroup G) (ψ : H →* ℂˣ) :
    indChar H ψ 1 = (Nat.card H : ℂ)⁻¹ * (Nat.card G : ℂ) := by
  rw [indChar_eq]
  congr 1
  have key : ext0 H ψ 1 = 1 := by
    unfold ext0
    rw [dif_pos H.one_mem]
    have e1 : (⟨1, H.one_mem⟩ : H) = 1 := rfl
    rw [e1, map_one, Units.val_one]
  simp [key, Nat.card_eq_fintype_card]

theorem indChar_central (H : Subgroup G) (ψ : H →* ℂˣ) (z : G) (hz : z ∈ H)
    (hc : ∀ x : G, x⁻¹ * z * x = z) :
    indChar H ψ z = (Nat.card H : ℂ)⁻¹ * ((Nat.card G : ℂ) * ((ψ ⟨z, hz⟩ : ℂˣ) : ℂ)) := by
  rw [indChar_eq]
  congr 1
  have key : ∀ x : G, ext0 H ψ (x⁻¹ * z * x) = ((ψ ⟨z, hz⟩ : ℂˣ) : ℂ) := by
    intro x
    rw [hc x]
    unfold ext0
    rw [dif_pos hz]
  rw [Finset.sum_congr rfl (fun x _ => key x)]
  simp [Nat.card_eq_fintype_card]

theorem indChar_top_one (g : G) : indChar (⊤ : Subgroup G) 1 g = 1 := by
  rw [indChar_eq]
  have key : ∀ x : G, ext0 (⊤ : Subgroup G) 1 (x⁻¹ * g * x) = 1 := by
    intro x
    unfold ext0
    rw [dif_pos (Subgroup.mem_top _)]
    simp
  have hne : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [key, Nat.card_eq_fintype_card, hne]

/-- First orthogonality relation applied to a monomial irreducible character:
the squared absolute values of an irreducible `indChar H ψ` sum to `|G|`. -/
theorem sum_normSq (H : Subgroup G) (ψ : H →* ℂˣ) {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (hρ : ρ.IsIrreducible)
    (hχ : ρ.character = indChar H ψ) :
    ∑ g : G, Complex.normSq (indChar H ψ g) = (Nat.card G : ℝ) := by
  have := hρ
  have hne : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hne
  have h := Representation.char_orthonormal ρ ρ
  rw [if_pos ⟨Representation.Equiv.refl ρ⟩, hχ] at h
  have h2 : ∑ g : G, indChar H ψ g * indChar H ψ g⁻¹ = (Nat.card G : ℂ) := by
    have h' := congrArg (fun t => (Nat.card G : ℂ) * t) h
    simpa [mul_inv_cancel_left₀ hne] using h'
  have h3 : ((∑ g : G, Complex.normSq (indChar H ψ g) : ℝ) : ℂ) = ((Nat.card G : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_natCast, ← h2]
    apply Finset.sum_congr rfl
    intro g _
    rw [indChar_inv, Complex.mul_conj]
  exact_mod_cast h3

theorem one_mem_mcd : (1 : ℂ) ∈ mcd G := by
  refine ⟨fun _ => 1, ⟨ℂ, inferInstance, inferInstance, inferInstance,
    (1 : Representation ℂ G ℂ), ?_, ?_⟩, ⟨⊤, 1, ?_⟩, rfl⟩
  · apply irr_of
    intro W _
    exact eq_bot_or_eq_top W
  · funext g
    simp [Representation.character]
  · funext g
    rw [indChar_top_one]

end generic

/-! ## The group `SL(2,3)` as a multiplication table on `Fin 24` -/

def T : Type := Fin 24

instance : DecidableEq T := inferInstanceAs (DecidableEq (Fin 24))
instance : Fintype T := inferInstanceAs (Fintype (Fin 24))

/-- The index of an element. -/
def tv (t : T) : Nat := Fin.val t

def el (n : Nat) : T := (⟨n % 24, Nat.mod_lt _ (by decide)⟩ : Fin 24)

instance : Mul T := ⟨fun a b => el ((mulTab.getD (tv a) []).getD (tv b) 0)⟩
instance : One T := ⟨el 0⟩
instance : Inv T := ⟨fun a => el (invTab.getD (tv a) 0)⟩

theorem T_assoc : ∀ a b c : T, a * b * c = a * (b * c) := by decide +kernel
theorem T_one_mul : ∀ a : T, 1 * a = a := by decide +kernel
theorem T_inv_mul : ∀ a : T, a⁻¹ * a = 1 := by decide +kernel

instance : Group T := Group.ofLeftAxioms T_assoc T_one_mul T_inv_mul

theorem card_T : Nat.card T = 24 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

/-! ### Derived series -/

theorem Q_mul : ∀ a b : T, tv a < 8 → tv b < 8 → tv (a * b) < 8 := by
  decide +kernel
theorem Q_inv : ∀ a : T, tv a < 8 → tv a⁻¹ < 8 := by decide +kernel
theorem Z_mul : ∀ a b : T, tv a < 2 → tv b < 2 → tv (a * b) < 2 := by
  decide +kernel
theorem Z_inv : ∀ a : T, tv a < 2 → tv a⁻¹ < 2 := by decide +kernel

/-- The quaternion subgroup (the elements of order dividing 4). -/
def Q : Subgroup T where
  carrier := {t | tv t < 8}
  mul_mem' := fun {a b} ha hb => Q_mul a b ha hb
  one_mem' := by show tv (1 : T) < 8; decide
  inv_mem' := fun {a} ha => Q_inv a ha

/-- The centre `{1, -1}`. -/
def Zc : Subgroup T where
  carrier := {t | tv t < 2}
  mul_mem' := fun {a b} ha hb => Z_mul a b ha hb
  one_mem' := by show tv (1 : T) < 2; decide
  inv_mem' := fun {a} ha => Z_inv a ha

theorem comm1 : ∀ a b : T, tv (a * b * a⁻¹ * b⁻¹) < 8 := by decide +kernel
theorem comm2 : ∀ a b : T, tv a < 8 → tv b < 8 → tv (a * b * a⁻¹ * b⁻¹) < 2 := by
  decide +kernel
theorem comm3 : ∀ a b : T, tv a < 2 → tv b < 2 → a * b * a⁻¹ * b⁻¹ = 1 := by
  decide +kernel

theorem d1 : derivedSeries T 1 ≤ Q := by
  show ⁅(⊤ : Subgroup T), ⊤⁆ ≤ Q
  rw [Subgroup.commutator_le]
  intro a _ b _
  exact comm1 a b

theorem d2 : derivedSeries T 2 ≤ Zc := by
  show ⁅derivedSeries T 1, derivedSeries T 1⁆ ≤ Zc
  refine (Subgroup.commutator_mono d1 d1).trans ?_
  rw [Subgroup.commutator_le]
  intro a ha b hb
  exact comm2 a b ha hb

theorem d3 : derivedSeries T 3 = ⊥ := by
  rw [eq_bot_iff]
  show ⁅derivedSeries T 2, derivedSeries T 2⁆ ≤ ⊥
  refine (Subgroup.commutator_mono d2 d2).trans ?_
  rw [Subgroup.commutator_le]
  intro a ha b hb
  exact Subgroup.mem_bot.2 (comm3 a b ha hb)

theorem T_solvable : Group.IsSolvable T := ⟨⟨3, d3⟩⟩

theorem wit_ne : el 2 * el 8 * (el 2)⁻¹ * (el 8)⁻¹ * (el 2 * el 16 * (el 2)⁻¹ * (el 16)⁻¹) *
    (el 2 * el 8 * (el 2)⁻¹ * (el 8)⁻¹)⁻¹ * (el 2 * el 16 * (el 2)⁻¹ * (el 16)⁻¹)⁻¹ ≠ (1 : T) := by
  decide +kernel

theorem d2_ne : derivedSeries T 2 ≠ ⊥ := by
  intro h
  have hm : _ ∈ ⁅⁅(⊤ : Subgroup T), ⊤⁆, ⁅(⊤ : Subgroup T), ⊤⁆⁆ :=
    Subgroup.commutator_mem_commutator
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top (el 2)) (Subgroup.mem_top (el 8)))
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top (el 2)) (Subgroup.mem_top (el 16)))
  have hm' : _ ∈ derivedSeries T 2 := hm
  rw [h, Subgroup.mem_bot] at hm'
  exact wit_ne hm'

/-! ### The monomial irreducible character of degree 3 -/

/-- The integral 3-dimensional representation: conjugation on the three quaternion axes. -/
def rhoZ (g : T) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun r c => (repTab.getD (tv g) []).getD (3 * r.val + c.val) 0

theorem rhoZ_one : rhoZ 1 = 1 := by decide +kernel
theorem rhoZ_mul : ∀ a b : T, rhoZ (a * b) = rhoZ a * rhoZ b := by decide +kernel

noncomputable def rho : Representation ℂ T (Fin 3 → ℂ) where
  toFun g := Matrix.toLin' ((Int.castRingHom ℂ).mapMatrix (rhoZ g))
  map_one' := by rw [rhoZ_one, map_one, Matrix.toLin'_one]; rfl
  map_mul' a b := by rw [rhoZ_mul, map_mul, Matrix.toLin'_mul]; rfl

def trZ (g : T) : ℤ := rhoZ g 0 0 + rhoZ g 1 1 + rhoZ g 2 2

theorem rho_char (g : T) : rho.character g = (trZ g : ℂ) := by
  show LinearMap.trace ℂ _ (Matrix.toLin' ((Int.castRingHom ℂ).mapMatrix (rhoZ g))) = _
  rw [Matrix.trace_toLin'_eq]
  simp [Matrix.trace, Fin.sum_univ_three, trZ]

def wa (i j : Fin 3) : T := el ((waTab.getD i.val []).getD j.val 0)
def wb (i j : Fin 3) : T := el ((wbTab.getD i.val []).getD j.val 0)

theorem w_spec : ∀ i j : Fin 3, rhoZ (wa i j) + rhoZ (wb i j) =
    Matrix.of fun r c => if r = j ∧ c = i then (2 : ℤ) else 0 := by decide +kernel

theorem rho_apply (g : T) (v : Fin 3 → ℂ) :
    rho g v = ((Int.castRingHom ℂ).mapMatrix (rhoZ g)).mulVec v := rfl

theorem w_apply (i j : Fin 3) (v : Fin 3 → ℂ) :
    rho (wa i j) v + rho (wb i j) v = Pi.single j (2 * v i) := by
  rw [rho_apply, rho_apply, ← Matrix.add_mulVec, ← map_add, w_spec]
  ext l
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp [Matrix.mulVec, dotProduct]

theorem rho_irr : rho.IsIrreducible := by
  apply irr_of
  intro W hW
  by_cases hb : W = ⊥
  · exact Or.inl hb
  · right
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).1 hb
    have hex : ∃ i, v i ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact hv0 (funext hc)
    obtain ⟨i, hi⟩ := hex
    have hs : ∀ j, (Pi.single j (1 : ℂ) : Fin 3 → ℂ) ∈ W := by
      intro j
      have h1 : (Pi.single j (2 * v i) : Fin 3 → ℂ) ∈ W := by
        rw [← w_apply]
        exact W.add_mem (hW _ v hv) (hW _ v hv)
      have h2 := W.smul_mem (2 * v i)⁻¹ h1
      have e : (2 * v i)⁻¹ • (Pi.single j (2 * v i) : Fin 3 → ℂ) = Pi.single j 1 := by
        rw [← Pi.single_smul, smul_eq_mul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hi)]
      rwa [e] at h2
    rw [eq_top_iff]
    intro w _
    have hw : w = ∑ j, w j • (Pi.single j (1 : ℂ) : Fin 3 → ℂ) := by
      ext l
      fin_cases l <;> simp [Pi.single_apply]
    rw [hw]
    exact W.sum_mem (fun j _ => W.smul_mem _ (hs j))

def fZ (t : T) : ℤˣ := if tv t < 4 then 1 else -1

theorem fZ_mul : ∀ a b : T, tv a < 8 → tv b < 8 → fZ (a * b) = fZ a * fZ b := by
  decide +kernel

def psiQ : Q →* ℤˣ where
  toFun h := fZ h.1
  map_one' := by show fZ (1 : T) = 1; decide
  map_mul' a b := fZ_mul a.1 b.1 a.2 b.2

noncomputable def psi : Q →* ℂˣ := (Units.map (Int.castRingHom ℂ).toMonoidHom).comp psiQ

def psiZ (t : T) : ℤ := if tv t < 8 then (if tv t < 4 then 1 else -1) else 0

theorem ext0_psi (t : T) : ext0 Q psi t = (psiZ t : ℂ) := by
  unfold ext0 psiZ
  by_cases h : t ∈ Q
  · have h8 : tv t < 8 := h
    rw [dif_pos h, if_pos h8]
    by_cases h4 : tv t < 4 <;> simp [psi, psiQ, fZ, h4]
  · have h8 : ¬ tv t < 8 := h
    rw [dif_neg h, if_neg h8]
    simp

theorem psi_sum : ∀ g : T, ∑ x : T, psiZ (x⁻¹ * g * x) = 8 * trZ g := by decide +kernel

instance : DecidablePred (fun t : T => t ∈ Q) := fun t => inferInstanceAs (Decidable (tv t < 8))

theorem card_Q : Nat.card Q = 8 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide +kernel

theorem ind_psi (g : T) : indChar Q psi g = (trZ g : ℂ) := by
  rw [indChar_eq, card_Q]
  have e : ∑ x : T, ext0 Q psi (x⁻¹ * g * x) = ((∑ x : T, psiZ (x⁻¹ * g * x) : ℤ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl (fun x _ => ext0_psi _)
  rw [e, psi_sum]
  push_cast
  ring

theorem trZ_one : trZ 1 = 3 := by decide +kernel

theorem three_mem_mcd : (3 : ℂ) ∈ mcd T := by
  refine ⟨indChar Q psi, ⟨Fin 3 → ℂ, inferInstance, inferInstance, inferInstance, rho, rho_irr, ?_⟩,
    ⟨Q, psi, rfl⟩, ?_⟩
  · funext g
    rw [rho_char, ind_psi]
  · rw [ind_psi, trZ_one]
    norm_num

/-! ### No other degree occurs -/

theorem sq_prod : ∀ g : T, ∃ a b : T, g = a * a * (b * b) := by decide +kernel
theorem invol : ∀ g : T, g * g = 1 → g = 1 ∨ g = el 1 := by decide +kernel
theorem central : ∀ x : T, x⁻¹ * el 1 * x = el 1 := by decide +kernel
theorem one_ne_z : (1 : T) ≠ el 1 := by decide +kernel

theorem card_ne_12 (H : Subgroup T) : Nat.card H ≠ 12 := by
  intro h
  have hi : H.index = 2 := by
    have h1 := H.card_mul_index
    rw [h, card_T] at h1
    omega
  have ht : H = ⊤ := by
    rw [eq_top_iff]
    intro g _
    obtain ⟨a, b, rfl⟩ := sq_prod g
    exact H.mul_mem (Subgroup.mul_self_mem_of_index_two hi a)
      (Subgroup.mul_self_mem_of_index_two hi b)
  rw [ht, Subgroup.card_top, card_T] at h
  omega

theorem z_mem_of_even (H : Subgroup T) (hd : 2 ∣ Nat.card H) : el 1 ∈ H := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨h, hh⟩ := exists_prime_orderOf_dvd_card' 2 hd
  have h2 : (h : T) * (h : T) = 1 := by
    have h3 := pow_orderOf_eq_one h
    rw [hh, pow_two] at h3
    exact congrArg Subtype.val h3
  have hne : (h : T) ≠ 1 := by
    intro e
    have e1 : h = 1 := Subtype.ext e
    rw [e1, orderOf_one] at hh
    omega
  rcases invol (h : T) h2 with e | e
  · exact absurd e hne
  · rw [← e]; exact h.2

theorem mcd_sub (z : ℂ) (hz : z ∈ mcd T) : z = 1 ∨ z = 3 := by
  obtain ⟨χ, ⟨V, i1, i2, i3, ρ, hρ, hχ⟩, ⟨H, ψ, hm⟩, rfl⟩ := hz
  subst hm
  have hsum := sum_normSq H ψ ρ hρ hχ
  rw [card_T] at hsum
  have hdvd := Subgroup.card_subgroup_dvd_card H
  rw [card_T] at hdvd
  have h12 := card_ne_12 H
  have hpos : 0 < Nat.card H := Nat.card_pos
  have h1 : indChar H ψ 1 = (((24 / (Nat.card H : ℝ)) : ℝ) : ℂ) := by
    rw [indChar_one, card_T]
    push_cast
    ring
  have hn1 : Complex.normSq (indChar H ψ 1) = (24 / (Nat.card H : ℝ)) ^ 2 := by
    rw [h1, Complex.normSq_ofReal]
    ring
  have hA : (24 / (Nat.card H : ℝ)) ^ 2 ≤ 24 := by
    rw [← hn1]
    have := Finset.single_le_sum (f := fun g : T => Complex.normSq (indChar H ψ g))
      (fun g _ => Complex.normSq_nonneg _) (Finset.mem_univ (1 : T))
    rw [hsum] at this
    exact_mod_cast this
  have hB : 2 ∣ Nat.card H → 2 * (24 / (Nat.card H : ℝ)) ^ 2 ≤ 24 := by
    intro hd
    have hzm := z_mem_of_even H hd
    have hz2 : Complex.normSq (indChar H ψ (el 1)) = Complex.normSq (indChar H ψ 1) := by
      rw [indChar_central H ψ (el 1) hzm central, indChar_one, ← mul_assoc, map_mul,
        Complex.normSq_eq_norm_sq ((ψ ⟨el 1, hzm⟩ : ℂˣ) : ℂ), norm_psi]
      simp
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun g : T => Complex.normSq (indChar H ψ g))
      (Finset.subset_univ ({1, el 1} : Finset T)) (fun g _ _ => Complex.normSq_nonneg _)
    rw [Finset.sum_pair one_ne_z, hsum, hz2, hn1] at this
    have h24 : ((24 : ℕ) : ℝ) = 24 := by norm_num
    rw [h24] at this
    linarith
  have hgoal : ∀ n : ℕ, Nat.card H = n → n ∣ 24 → n ≠ 12 → 0 < n → (24 / (n : ℝ)) ^ 2 ≤ 24 →
      (2 ∣ n → 2 * (24 / (n : ℝ)) ^ 2 ≤ 24) → (24 / (n : ℝ) = 1 ∨ 24 / (n : ℝ) = 3) := by
    intro n _ hd hn12 hn0 hA' hB'
    have hle : n ≤ 24 := Nat.le_of_dvd (by norm_num) hd
    interval_cases n <;> first
      | omega
      | (exfalso; norm_num at hA'; done)
      | (exfalso; have hB2 := hB' (by norm_num); norm_num at hB2; done)
      | (left; norm_num; done)
      | (right; norm_num; done)
  rcases hgoal _ rfl hdvd h12 hpos hA hB with e | e
  · left; rw [h1, e]; norm_num
  · right; rw [h1, e]; norm_num

theorem mcd_eq : mcd T = {1, 3} := by
  ext z
  constructor
  · intro hz
    rcases mcd_sub z hz with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro hz
    rcases hz with rfl | rfl
    · exact one_mem_mcd
    · exact three_mem_mcd

end OMA.P313986

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_313986.main) := fun h =>
  OMA.P313986.d2_ne (h OMA.P313986.T OMA.P313986.T_solvable
    (by rw [OMA.P313986.mcd_eq]; exact Set.ncard_pair (by norm_num)))
