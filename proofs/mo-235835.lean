import OMAStatements.S_mo_235835
import Mathlib
open OMA.S_mo_235835
private theorem criterion (G : Type*) [Group G] (n : ℕ) (x : Q G n) : eps G n x = 0 ↔ ¬ IsUnit x := by
  constructor
  · intro h u
    simpa [h] using u.map (eps G n)
  · contrapose!
    intro h
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    let c := algebraMap ℚ (R G) ((aug G a)⁻¹)
    have hc : aug G c = (aug G a)⁻¹ := AlgHom.commutes (MonoidAlgebra.lift ℚ ℚ G 1) _
    change aug G a ≠ 0 at h
    have hm : c*a-1 ∈ I G := by change aug G (c*a-1) = 0; simp [hc,h]
    let p := Ideal.Quotient.mk (J G n)
    have hn : IsNilpotent (p (c*a-1)) := ⟨n+1, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hm _)⟩
    have hu := hn.isUnit_one_add
    simp only [map_sub,map_mul,map_one,add_sub_cancel] at hu
    have uc : IsUnit (p c) := ((isUnit_iff_ne_zero.mpr (inv_ne_zero h)).map (algebraMap ℚ (R G))).map p
    have hh := Units.inv_mul uc.unit
    simp only [IsUnit.unit_spec] at hh
    have he : p a = (↑(uc.unit⁻¹) : Q G n) * (p c * p a) := by rw [← mul_assoc, hh, one_mul]
    change IsUnit (p a)
    rw [he]; exact (uc.unit⁻¹).isUnit.mul hu
private theorem compat (G : Type*) [Group G] (n : ℕ) (x : Q G (n+1)) : eps G n (down G n x) = eps G (n+1) x := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl
private theorem lc (G : Type*) [Group G] (x : limRing G) : (∀ n, eps G n (x.val n) = 0) ↔ ¬ IsUnit x := by
  classical
  have eqv (n : ℕ) : eps G n (x.val n) = eps G 0 (x.val 0) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [← compat, x.property n, ih]
  constructor
  · intro h u
    apply (criterion G 0 _).mp (h 0)
    exact (u.map (limRing G).subtype).map (Pi.evalRingHom _ 0)
  · contrapose!
    rintro ⟨k,h⟩
    have u (n : ℕ) : IsUnit (x.val n) := by by_contra hn; exact h ((eqv k).trans ((eqv n).symm.trans ((criterion G n _).mpr hn)))
    let y : limRing G := ⟨fun n => ↑((u n).unit⁻¹), fun n => by
      have e : Units.map (down G n).toMonoidHom (u (n+1)).unit = (u n).unit := Units.ext (by simpa using x.property n)
      exact congrArg (fun z : (Q G n)ˣ => (↑(z⁻¹) : Q G n)) e⟩
    apply isUnit_iff_exists.mpr
    refine ⟨y, ?_, ?_⟩ <;> apply Subtype.ext <;> funext n
    · change x.val n * ↑((u n).unit⁻¹) = 1
      simpa only [IsUnit.unit_spec] using Units.mul_inv (u n).unit
    · change ↑((u n).unit⁻¹) * x.val n = 1
      simpa only [IsUnit.unit_spec] using Units.inv_mul (u n).unit
private theorem autos {A : Type*} [Ring A] (f : A ≃+* A) (x : A) : IsUnit (f x) ↔ IsUnit x := by
  constructor
  · intro h; simpa using h.map f.symm
  · intro h; exact h.map f
theorem OMA.solution : type_of% @OMA.S_mo_235835.main := by
  intro G _
  constructor
  · intro n f x; rw [criterion, criterion]; exact not_congr (autos f x)
  · intro f x; rw [lc, lc]; exact not_congr (autos f x)
