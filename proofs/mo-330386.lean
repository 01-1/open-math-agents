import OMAStatements.S_mo_330386
import Mathlib
open Matrix OMA.S_mo_330386
 theorem OMA.solution : type_of% @OMA.S_mo_330386.main := by
  classical
  intro n A ⟨j,hj⟩
  let B := A.submatrix id j
  refine ⟨B.det.natAbs, ?_⟩
  intro q inst hq
  let f := Int.castRingHom (ZMod q)
  let M := A.map f
  let N := B.map f
  have hd : N.det ≠ 0 := by
    rw [show N.det = f B.det from (RingHom.map_det f B).symm]
    intro hh
    have hh' := (ZMod.intCast_zmod_eq_zero_iff_dvd B.det q).mp hh
    have hh'' := Int.natAbs_dvd_natAbs.mpr hh'
    exact (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hj) hq) hh''
  unfold expSum
  apply Finset.sum_eq_zero
  intro a ha
  split_ifs with hp
  · obtain ⟨b,hb⟩ := hp
    let L : (Fin n → ZMod q) →+ ZMod q := { toFun := fun h => a ⬝ᵥ M.mulVec h, map_zero' := by simp, map_add' := fun x y => by simp [Matrix.mulVec_add, dotProduct_add] }
    let ψ := ZMod.stdAddChar.compAddMonoidHom L
    change ∑ h, ψ h = 0
    apply AddChar.sum_eq_zero_of_ne_one
    intro he
    have hz (x : Fin n → ZMod q) : L x = 0 := by
      have hh := DFunLike.congr_fun he x
      change (ZMod.toCircle (L x) : ℂ) = 1 at hh
      apply ZMod.injective_toCircle
      apply Circle.coe_injective
      simpa using hh
    have hv : a ᵥ* N = 0 := by
      funext i
      have hh := hz (Pi.single (j i) 1)
      change a ⬝ᵥ M.mulVec _ = 0 at hh
      simpa [Matrix.mulVec_single, N, M, B, Matrix.vecMul, Matrix.col, dotProduct] using hh
    have hs := congrArg (fun v => v ᵥ* N.adjugate) hv
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate] at hs
    have hs' : N.det • a = 0 := by
      simpa [smul_eq_mul, Matrix.vecMul_smul] using hs
    apply hd
    calc N.det = N.det * (a ⬝ᵥ b) := by rw [hb,mul_one]
         _ = (N.det • a) ⬝ᵥ b := by simp [smul_dotProduct]
         _ = 0 := by rw [hs']; simp
  · rfl
