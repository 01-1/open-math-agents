import OMAStatements.S_mo_424
import Mathlib

namespace MO424
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
private noncomputable def inclusion : ℚ →ₗ[ℚ] ℚ_[2] := Algebra.linearMap ℚ ℚ_[2]
private theorem inc_ker : inclusion.ker = ⊥ := LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℚ_[2]).injective
private noncomputable def proj : ℚ_[2] →ₗ[ℚ] ℚ := Classical.choose (LinearMap.exists_leftInverse_of_injective inclusion inc_ker)
private theorem proj_inc (r : ℚ) : proj (r : ℚ_[2]) = r := by
  have h := Classical.choose_spec (LinearMap.exists_leftInverse_of_injective inclusion inc_ker)
  exact DFunLike.congr_fun h r
private noncomputable def f : ℤ_[2] →+ AddCircle (1 : ℚ) :=
  (QuotientAddGroup.mk' _).comp (proj.toAddMonoidHom.comp (PadicInt.Coe.ringHom.toAddMonoidHom))
private abbrev G := Multiplicative ℤ_[2]
private abbrev X := Multiplicative f.range
private noncomputable def h : G →* X := AddMonoidHom.toMultiplicative f.rangeRestrict
private noncomputable instance act : MulAction G X := MulAction.compHom X h
private instance trans : MulAction.IsPretransitive G X := ⟨fun x y => by
  obtain ⟨a,ha⟩ := (y * x⁻¹).toAdd.property
  refine ⟨Multiplicative.ofAdd a, ?_⟩
  change h _ * x = y
  have : h (Multiplicative.ofAdd a) = y * x⁻¹ := Subtype.ext ha
  rw [this]; group⟩
private theorem unbounded (n : ℕ) : ∃ (g : G) (x : X), Function.Injective (fun i : Fin n => g ^ (i : ℕ) • x) := by
  let d : ℕ := 2*n+1
  let r : ℚ := (d : ℚ)⁻¹
  have hd : Odd d := ⟨n, by dsimp [d]⟩
  have hn1 : ‖(d : ℚ_[2])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr hd.coprime_two_left
  have hn : ‖(r : ℚ_[2])‖ ≤ 1 := by simp [r, hn1]
  let a : ℤ_[2] := ⟨(r : ℚ_[2]), hn⟩
  refine ⟨Multiplicative.ofAdd a, 1, ?_⟩
  intro i j hij
  change h _ * 1 = h _ * 1 at hij
  simp only [mul_one, map_pow] at hij
  have he := congrArg (fun z : X => z.toAdd.val) hij
  change (i : ℕ) • (f a) = (j : ℕ) • (f a) at he
  have hf : f a = (r : AddCircle (1 : ℚ)) := by change ((proj (r : ℚ_[2]) : ℚ) : AddCircle (1 : ℚ)) = _; rw [proj_inc]
  rw [hf] at he
  have he' : (((i : ℕ) : ℚ) * r - ((j : ℕ) : ℚ) * r : ℚ) ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change (((((i : ℕ) : ℚ) * r - ((j : ℕ) : ℚ) * r : ℚ)) : AddCircle (1 : ℚ)) = 0
    simpa [← nsmul_eq_mul, sub_eq_zero] using he
  obtain ⟨k,hk⟩ := he'
  simp only [zsmul_eq_mul, mul_one] at hk
  have hd0 : (d : ℚ) ≠ 0 := by dsimp [d]; positivity
  dsimp [r] at hk
  field_simp [hd0] at hk
  have H : k * (d : ℤ) = (i : ℕ) - ((j : ℕ) : ℤ) := by exact_mod_cast hk
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  dsimp [d] at H
  push_cast at H
  rcases lt_trichotomy k 0 with hk|hk|hk <;> nlinarith
private theorem bounded (g : G) (x : X) : (Set.range fun i : ℤ => g ^ i • x).Finite := by
  let q := proj (g.toAdd : ℚ_[2])
  have hq : (q.den : ℤ) • f g.toAdd = 0 := by
    change (q.den : ℤ) • (q : AddCircle (1 : ℚ)) = 0
    rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff]
    exact ⟨q.num, by simp [zsmul_eq_mul, Rat.den_mul_eq_num]⟩
  have hg : h g ^ q.den = 1 := by
    apply Subtype.ext
    change q.den • f g.toAdd = 0
    simpa using hq
  have hf : (Set.range fun i : ℤ => h g ^ i).Finite := by
    exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨q.den, q.den_pos, hg⟩).finite_zpowers
  apply (hf.image (fun z => z * x)).subset
  rintro _ ⟨i,rfl⟩
  exact ⟨_, ⟨i,rfl⟩, by change h g ^ i * x = h (g ^ i) * x; rw [map_zpow]⟩
end MO424

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_424.main) := by
  intro H
  obtain ⟨g,x,hx⟩ := H MO424.G MO424.X MO424.unbounded
  exact hx (MO424.bounded g x)
