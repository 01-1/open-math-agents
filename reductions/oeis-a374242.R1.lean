import OMAStatements.S_oeis_a374242
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.FinRange

/-!
The matrix for the identity permutation sends every integral vector onto the
whole integer lattice in dimensions divisible by four. Its second row differences
act on a vector as x(i) + x(i+2), so a two-step recurrence solves every row up
to an affine error. Two period-four vectors correct the intercept and slope.
Every even determinant is divisible by four: reversal splits its determinant into two
factors that agree modulo two. For dimension 15, cycling the last three diagonal values gives an integral
inverse. Explicit small determinants also settle dimensions 3, 5, 7, 11, and 19.
In dimension 6 the two three-by-three reversal factors give a direct check of all 120 cases.
In odd dimensions the identity has absolute determinant 2⌊n/4⌋+1. In dimensions
n=4k+2≥6, swapping the final two diagonal values gives absolute determinant 9.
A Schur complement with upper-left entry 0 and off-diagonal entries 3 proves this bound.
-/

open scoped BigOperators
open Finset Matrix OMA.S_oeis_a374242
namespace OMA.A374242.Natural
open Finset OMA.S_oeis_a374242

set_option maxHeartbeats 5000000 in
/-- Taking consecutive second row differences and applying the inverse of
`x i ↦ x i + x (i-2)` leaves an identity block and a two by two corner.
Four successive terms in each corner sum give the same increment. -/
private theorem natural_determinants :
    (∀ h : ℕ, (toep (n:=4*h+1) (Equiv.refl _)).det=2*(h:ℤ)+1) ∧
    (∀ h : ℕ, (toep (n:=4*h+3) (Equiv.refl _)).det= -(2*(h:ℤ)+1)) := by
  let kernel (i j : ℕ) : ℤ :=
    if i<j then 0 else if (i-j)%4=0 then 1 else if (i-j)%4=2 then -1 else 0
  let initial (r i : ℕ) : ℤ :=
    if r=0 then (if i=0 then 1 else (i:ℤ)) else (if 2 ≤ i then -1 else 0)
  let corner (n r j : ℕ) : ℤ := ∑ i ∈ range n, initial r i * kernel i j
  have kernel_diag (i : ℕ) : kernel i i=1 := by simp [kernel]
  have step_two (i j : ℕ) (h : 2 ≤ i) :
      kernel i j+kernel (i-2) j=if i=j then 1 else 0 := by
    unfold kernel
    split_ifs <;> omega
  have corner_four (h r j : ℕ) (hr : r ≤ 1) (hj : j ≤ 1) :
      corner (4*(h+1)+5) r j=corner (4*h+5) r j+
        (if r=0 then (if j=0 then 2 else -2) else 0) := by
    have hlen : 4*(h+1)+5=4*h+5+1+1+1+1 := by omega
    rw [hlen]
    simp only [corner,Finset.sum_range_succ]
    -- Expanding all four new terms leaves a constant in each of the four cells.
    rcases (show r=0 ∨ r=1 by omega) with rfl|rfl <;>
      rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;>
      simp (disch := omega) [initial,kernel] <;> omega
  have corner_three (h r j : ℕ) (hr : r ≤ 1) (hj : j ≤ 1) :
      corner (4*(h+1)+3) r j=corner (4*h+3) r j+
        (if r=0 then (if j=0 then -2 else 2) else 0) := by
    have hlen : 4*(h+1)+3=4*h+3+1+1+1+1 := by omega
    rw [hlen]
    simp only [corner,Finset.sum_range_succ]
    rcases (show r=0 ∨ r=1 by omega) with rfl|rfl <;>
      rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;>
      simp (disch := omega) [initial,kernel] <;> omega
  have corners_one (h : ℕ) : corner (4*h+5) 0 0 = 2*(h:ℤ)+3 ∧
      corner (4*h+5) 1 0=0 ∧ corner (4*h+5) 1 1=1 := by
    induction h with
    | zero => decide
    | succ h ih =>
      have a := corner_four h 0 0 (by decide) (by decide)
      have b := corner_four h 1 0 (by decide) (by decide)
      have c := corner_four h 1 1 (by decide) (by decide)
      simp only [↓reduceIte, Nat.one_ne_zero] at a b c
      exact ⟨by omega,by omega,by omega⟩
  have corners_three (h : ℕ) : corner (4*h+3) 0 1=2*(h:ℤ)+1 ∧
      corner (4*h+3) 1 0=1 ∧ corner (4*h+3) 1 1=0 := by
    induction h with
    | zero => decide
    | succ h ih =>
      have a := corner_three h 0 1 (by decide) (by decide)
      have b := corner_three h 1 0 (by decide) (by decide)
      have c := corner_three h 1 1 (by decide) (by decide)
      simp only [↓reduceIte,Nat.one_ne_zero] at a b c
      exact ⟨by omega,by omega,by omega⟩
  let entry (i j : ℕ) : ℤ :=
    if i=j then 1 else if i<j then (j:ℤ)-i else (i:ℤ)-j
  have entry_refl {n : ℕ} (i j : Fin n) :
      toep (Equiv.refl (Fin (n-1))) i j = entry i j := by
    change (if _ then _ else if _ : _ then _ else _) = _
    simp only [Equiv.refl_apply]
    unfold entry
    have hi := i.isLt
    have hj := j.isLt
    have habs := Int.natCast_natAbs ((i.val:ℤ)-j.val)
    by_cases h : 0 ≤ (i.val:ℤ)-j.val
    · rw [abs_of_nonneg h] at habs
      split_ifs <;> try omega
      rw [Nat.cast_sub (by omega : 1 ≤ ((i.val:ℤ)-j.val).natAbs), Nat.cast_one, habs]
      ring
    · rw [abs_of_neg (by omega : (i.val:ℤ)-j.val < 0)] at habs
      split_ifs <;> try omega
      rw [Nat.cast_sub (by omega : 1 ≤ ((i.val:ℤ)-j.val).natAbs), Nat.cast_one, habs]
      ring
  let prev {n : ℕ} (h : ℕ) (i : Fin n) : Fin n := ⟨i.val-h,by have := i.isLt; omega⟩
  let delta (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
    (if j=i then 1 else 0) -
    (if j=prev 1 i then (if i.val=0 then 0 else if i.val=1 then 1 else 2) else 0) +
    (if j=prev 2 i then (if 2 ≤ i.val then 1 else 0) else 0)
  let green (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => kernel i.val j.val
  have det_green (n : ℕ) : (green n).det=1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp [green,kernel_diag]
    · intro i j h
      change i.val < j.val at h
      exact if_pos h
  have det_delta (n : ℕ) : (delta n).det=1 := by
    have diag (i : Fin n) : delta n i i=1 := by
      simp only [delta,Matrix.of_apply,↓reduceIte,Fin.ext_iff,prev]
      split_ifs <;> omega
    rw [Matrix.det_of_isLowerTriangular]
    · simp [diag]
    · intro i j h
      change i.val < j.val at h
      simp only [delta,Matrix.of_apply,Fin.ext_iff,prev]
      split_ifs <;> omega
  have delta_mul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
      (delta n*M) i j = M i j -
        (if i.val=0 then 0 else if i.val=1 then 1 else 2) * M (prev 1 i) j +
        (if 2 ≤ i.val then 1 else 0) * M (prev 2 i) j := by
    simp [Matrix.mul_apply,delta,sub_mul,add_mul,ite_mul,
      Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have rows {n : ℕ} (i j : Fin n) :
      (delta n*toep (n:=n) (Equiv.refl _)) i j =
        if i.val<2 then initial i.val j.val
        else (if j=i then 1 else 0)+(if j=prev 2 i then 1 else 0) := by
    rw [delta_mul]
    simp only [entry_refl,Fin.ext_iff,prev]
    by_cases hi : i.val<2
    · rw [if_pos hi]
      rcases (show i.val=0 ∨ i.val=1 by omega) with h|h <;>
        simp only [h,initial,entry] <;> split_ifs <;> first | contradiction | omega
    · rw [if_neg hi,if_neg (by omega : i.val≠0),if_neg (by omega : i.val≠1),if_pos (by omega : 2 ≤ i.val),one_mul]
      have diff (a b : ℕ) : entry (a+2) b - 2*entry (a+1) b + entry a b =
          (if b=a+2 then 1 else 0)+(if b=a then 1 else 0) := by
        unfold entry
        split_ifs <;> omega
      have h := diff (i.val-2) j.val
      rwa [show i.val-2+2=i.val by omega,show i.val-2+1=i.val-1 by omega] at h
  have transformed_low {n : ℕ} (i j : Fin n) (hi : 2 ≤ i.val) :
      (delta n*toep (n:=n) (Equiv.refl _)*green n) i j = if i=j then 1 else 0 := by
    rw [Matrix.mul_apply]
    simp only [rows,if_neg (by omega : ¬i.val<2),add_mul,
      ite_mul,one_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
    simpa only [green,Matrix.of_apply,prev,Fin.ext_iff] using step_two i.val j.val hi
  have transformed_high {n : ℕ} (i j : Fin n) (hi : i.val<2) :
      (delta n*toep (n:=n) (Equiv.refl _)*green n) i j=corner n i.val j.val := by
    rw [Matrix.mul_apply]
    simp only [rows,if_pos hi,green,Matrix.of_apply,corner]
    exact Fin.sum_univ_eq_sum_range (fun z => initial i.val z * kernel z j.val) n
  have determinant_corner (n : ℕ) (hn : 2 ≤ n) :
      (toep (n:=n) (Equiv.refl _)).det =
        corner n 0 0 * corner n 1 1 - corner n 0 1 * corner n 1 0 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    let A := toep (n:=2+m) (Equiv.refl _)
    let M := delta (2+m)*A*green (2+m)
    let e : Fin 2 ⊕ Fin m ≃ Fin (2+m) := finSumFinEquiv
    let X : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => corner (2+m) i.val j.val
    let Y : Matrix (Fin 2) (Fin m) ℤ := Matrix.of fun i j => M (e (.inl i)) (e (.inr j))
    have h : M.submatrix e e=Matrix.fromBlocks X Y 0 (1 : Matrix (Fin m) (Fin m) ℤ) := by
      ext (i|i) (j|j)
      · exact transformed_high _ _ (by change i.val<2; exact i.isLt)
      · rfl
      · change M (Fin.natAdd 2 i) (Fin.castAdd m j)=0
        rw [show M (Fin.natAdd 2 i) (Fin.castAdd m j)=_ from transformed_low _ _ (by simp)]
        split_ifs with eq
        · have := congrArg Fin.val eq
          simp at this
          omega
        · rfl
      · change M (Fin.natAdd 2 i) (Fin.natAdd 2 j)=(1 : Matrix (Fin m) (Fin m) ℤ) i j
        rw [show M (Fin.natAdd 2 i) (Fin.natAdd 2 j)=_ from transformed_low _ _ (by simp)]
        simp [Fin.ext_iff,Matrix.one_apply]
    have detM : M.det=A.det := by simp [M,Matrix.det_mul,det_delta,det_green]
    rw [←detM,←Matrix.det_submatrix_equiv_self e M,h,Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one,mul_one,Matrix.det_fin_two]
    rfl
  have natural_four_add_one (h : ℕ) :
      (toep (n:=4*h+1) (Equiv.refl _)).det=2*(h:ℤ)+1 := by
    cases h with
    | zero => simp [Matrix.det_unique,toep]
    | succ h =>
      have he : 4*(h+1)+1=4*h+5 := by omega
      rw [he,determinant_corner _ (by omega)]
      obtain ⟨a,b,c⟩ := corners_one h
      rw [a,b,c]; simp; omega
  have natural_four_add_three (h : ℕ) :
      (toep (n:=4*h+3) (Equiv.refl _)).det= -(2*(h:ℤ)+1) := by
    rw [determinant_corner _ (by omega)]
    obtain ⟨a,b,c⟩ := corners_three h
    rw [a,b,c]; ring
  exact ⟨natural_four_add_one,natural_four_add_three⟩

/-- In every odd dimension, the natural off-diagonal order gives the odd
absolute determinant 2⌊n/4⌋+1. -/
theorem identity_odd_formula (n : ℕ) (hn : Odd n) :
    (toep (n:=n) (Equiv.refl _)).det.natAbs=2*(n/4)+1 := by
  obtain ⟨s,hs⟩ := hn
  obtain ⟨h,hh|hh⟩ : ∃ h : ℕ, n=4*h+1 ∨ n=4*h+3 := ⟨n/4,by omega⟩
  · rw [hh]
    rw [natural_determinants.1]
    rw [show 2*(h:ℤ)+1=((2*h+1:ℕ):ℤ) by simp]
    change 2*h+1=_
    omega
  · rw [hh]
    rw [natural_determinants.2,Int.natAbs_neg]
    rw [show 2*(h:ℤ)+1=((2*h+1:ℕ):ℤ) by simp]
    change 2*h+1=_
    omega

end OMA.A374242.Natural

open Matrix
namespace OMA.S_oeis_a374242.Finite

/-- The two invariant halves of a centrosymmetric matrix give integral determinant factors. -/
theorem evenBlocks {p : Type} [Fintype p] [DecidableEq p] (C D : Matrix p p ℤ) :
    (fromBlocks C D D C).det = (C-D).det * (C+D).det := by
  let S : Matrix (p ⊕ p) (p ⊕ p) ℤ := fromBlocks (1 : Matrix p p ℤ) 1 0 1
  let L : Matrix (p ⊕ p) (p ⊕ p) ℤ := fromBlocks (C-D) 0 D (C+D)
  have hs : S.det=1 := (det_fromBlocks_zero₂₁ (1 : Matrix p p ℤ) (1 : Matrix p p ℤ) (1 : Matrix p p ℤ)).trans (by simp)
  have hm : fromBlocks C D D C * S = S*L := by
    rw [show S=fromBlocks (1 : Matrix p p ℤ) 1 0 1 from rfl,
      show L=fromBlocks (C-D) 0 D (C+D) from rfl,fromBlocks_multiply,fromBlocks_multiply]
    simp [add_comm]
  have hh := congrArg Matrix.det hm
  rw [det_mul,det_mul,hs,mul_one,one_mul] at hh
  exact hh.trans (det_fromBlocks_zero₁₂ (C-D) D (C+D))

/-- The antisymmetric and symmetric halves are 3 by 3. The 120 possible diagonal
orders either give a singular matrix or give determinant of absolute value at least 9. -/
theorem six_lower (σ : Equiv.Perm (Fin 5)) (hn : (toep (n:=6) σ).det ≠ 0) :
    9 ≤ (toep (n:=6) σ).det.natAbs := by
  let tri (a b c d e f : ℤ) := a*d*f-a*e*e-b*b*f+b*e*c+c*b*e-c*d*c
  let sixValue : List ℤ → ℤ := fun
    | [a,b,c,d,e] => tri (1-e) (a-d) (b-c) (1-c) (a-b) (1-a) *
        tri (1+e) (a+d) (b+c) (1+c) (a+b) (1+a)
    | _ => 0
  let value (i : Fin 5) : ℤ := (i.val : ℤ)+1
  let digits : List ℤ := List.ofFn (value ∘ σ)
  let standard : List ℤ := List.ofFn value
  have hd : (toep (n:=6) σ).det = sixValue digits := by
    let x (i : Fin 5) := ((σ i).val+1 : ℤ)
    let C : Matrix (Fin 3) (Fin 3) ℤ := !![1,x 0,x 1; x 0,1,x 0; x 1,x 0,1]
    let D : Matrix (Fin 3) (Fin 3) ℤ := !![x 4,x 3,x 2; x 3,x 2,x 1; x 2,x 1,x 0]
    let e : Fin 3 ⊕ Fin 3 ≃ Fin 6 := (Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans finSumFinEquiv
    have hm : (toep (n:=6) σ).submatrix e e = fromBlocks C D D C := by
      ext (i|i) (j|j) <;> fin_cases i <;> fin_cases j <;> rfl
    rw [← Matrix.det_submatrix_equiv_self e (toep (n:=6) σ),hm,evenBlocks,det_fin_three,det_fin_three]
    rfl
  let lowerBound (v : ℤ) := v == 0 || decide (9 ≤ v.natAbs)
  have all : standard.permutations'.all (fun a => lowerBound (sixValue a)) = true := by
    decide +kernel
  have hm : digits ∈ standard.permutations' := List.mem_permutations'.mpr (σ.ofFn_comp_perm value)
  have hc := List.all_eq_true.mp all digits hm
  rw [hd] at hn ⊢
  simpa [lowerBound,hn] using hc

end OMA.S_oeis_a374242.Finite

namespace OMA.R_oeis_a374242_R1

private theorem paired_det {p z : Type} [Fintype p] [DecidableEq p] [Fintype z] [DecidableEq z]
    (C D : Matrix p p ℤ) (V : Matrix p z ℤ) (W : Matrix z p ℤ) :
    let M := fromBlocks C (fun i => Sum.elim (D i) (V i))
      (fun i j => Sum.elim (fun u => D u j) (fun u => W u j) i)
      (fromBlocks C V W 1)
    2 ∣ M.det → 4 ∣ M.det := by
  intro M hm
  let S : Matrix (p ⊕ (p ⊕ z)) (p ⊕ (p ⊕ z)) ℤ := fromBlocks 1
    (fun i => Sum.elim ((1:Matrix p p ℤ) i) (fun _=>0)) 0 1
  let Q := fromBlocks (C+D) V (W+W) (1:Matrix z z ℤ)
  let L := fromBlocks (C-D) (0:Matrix p (p⊕z) ℤ)
      (fun i j => Sum.elim (fun u => D u j) (fun u => W u j) i) Q
  have idS : S.det=1 := by
    change (fromBlocks (1:Matrix p p ℤ) _ 0 (1:Matrix (p ⊕ z) (p ⊕ z) ℤ)).det=1
    exact (Matrix.det_fromBlocks_zero₂₁ (1:Matrix p p ℤ) _ (1:Matrix (p ⊕ z) (p ⊕ z) ℤ)).trans (by simp)
  have eq : M*S = S*L := by
    ext (i|i|i) (j|j|j) <;>
      simp [M,S,L,Q, Matrix.fromBlocks, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
        ite_mul, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq]
    abel
  have prod : M.det=(C-D).det*Q.det := by
    have h := congrArg Matrix.det eq
    rw [Matrix.det_mul,Matrix.det_mul,idS,mul_one,one_mul] at h
    exact h.trans (Matrix.det_fromBlocks_zero₁₂ (C-D) _ Q)
  have eq₂ : ((C-D).det : ZMod 2) = (Q.det : ZMod 2) := by
    rw [Int.cast_det,Int.cast_det]
    have hmat : Q.map (fun x => (x:ZMod 2)) =
        fromBlocks ((C-D).map (fun x => (x:ZMod 2))) (V.map (fun x => (x:ZMod 2)))
          0 (1 : Matrix z z (ZMod 2)) := by
      ext (i|i) (j|j) <;> simp [Q, Matrix.fromBlocks, Matrix.one_apply, ZModModule.sub_eq_add,
        ZModModule.add_self, apply_ite]
    rw [hmat,det_fromBlocks_zero₂₁,Matrix.det_one,mul_one]
  have hp : (M.det : ZMod 2)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 hm
  rw [prod,Int.cast_mul] at hp
  have hx : ((C-D).det : ZMod 2)=0 := by
    rw [← eq₂] at hp
    exact (show ∀ x : ZMod 2, x*x=0 → x=0 by decide) _ hp
  obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hx
  obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (eq₂ ▸ hx : (Q.det:ZMod 2)=0)
  exact ⟨u*v, by rw [prod,hu,hv]; ring⟩


/-- Reversal pairs the Toeplitz coordinates; only the middle coordinate can be fixed. -/
private theorem four_of_even {n : ℕ} (σ : Equiv.Perm (Fin (n-1))) :
    2 ∣ (toep (n:=n) σ).det → 4 ∣ (toep (n:=n) σ).det := by
  let m := n/2
  let t := n%2
  have ht : t≤1 := by dsimp [t]; omega
  have hn : n=2*m+t := by dsimp [m,t]; omega
  let l (i : Fin m) : Fin n := ⟨i.val, by omega⟩
  let r (i : Fin m) : Fin n := ⟨n-1-i.val, by have := i.isLt; omega⟩
  let z (i : Fin t) : Fin n := ⟨m+i.val, by have := i.isLt; omega⟩
  let f : (Fin m ⊕ (Fin m ⊕ Fin t)) → Fin n := Sum.elim l (Sum.elim r z)
  have ir : Function.Injective f := by
    intro i j
    rcases i with i | (i|i) <;> rcases j with j | (j|j) <;>
      simp only [f,Sum.elim_inl,Sum.elim_inr,Fin.ext_iff,l,r,z,
        Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] <;>
      have hi := i.isLt <;> have hj := j.isLt <;> omega
  have sur : Function.Surjective f := by
    intro j
    by_cases hj : Nat.lt j.val m
    · exact ⟨.inl ⟨j.val,hj⟩,Fin.ext rfl⟩
    by_cases hr : n-1-j.val < m
    · refine ⟨.inr (.inl ⟨n-1-j.val,hr⟩),Fin.ext ?_⟩
      change n-1-(n-1-j.val)=j.val
      have := j.isLt
      omega
    · refine ⟨.inr (.inr ⟨j.val-m,by have := j.isLt; omega⟩),Fin.ext ?_⟩
      change m+(j.val-m)=j.val
      omega
  let e := Equiv.ofBijective f ⟨ir,sur⟩
  let A := toep (n:=n) σ
  have same {i j u v : Fin n}
      (h : i.val+u.val=j.val+v.val ∨ i.val+v.val=j.val+u.val) : A i j=A u v := by
    have hd : ((i.val:ℤ)-j.val).natAbs = ((u.val:ℤ)-v.val).natAbs := by
      rcases h with h|h
      · rw [show (i.val:ℤ)-j.val = -((u.val:ℤ)-v.val) by omega,Int.natAbs_neg]
      · rw [show (i.val:ℤ)-j.val = (u.val:ℤ)-v.val by omega]
    simp only [A,toep,Matrix.of_apply,hd]
  let C : Matrix (Fin m) (Fin m) ℤ := fun i j => A (l i) (l j)
  let D : Matrix (Fin m) (Fin m) ℤ := fun i j => A (l i) (r j)
  let V : Matrix (Fin m) (Fin t) ℤ := fun i j => A (l i) (z j)
  let W : Matrix (Fin t) (Fin m) ℤ := fun i j => A (z i) (l j)
  let M := fromBlocks C (fun i => Sum.elim (D i) (V i))
    (fun i j => Sum.elim (fun u => D u j) (fun u => W u j) i)
    (fromBlocks C V W 1)
  have phys : A.submatrix e e=M := by
    ext (i|i|i) (j|j|j)
    all_goals try rfl
    case inr.inl.inl =>
      change A (r i) (l j)=A (l i) (r j)
      apply same; left; dsimp [l,r]; have := i.isLt; have := j.isLt; omega
    case inr.inl.inr.inl =>
      change A (r i) (r j)=A (l i) (l j)
      apply same; left; dsimp [l,r]; have := i.isLt; have := j.isLt; omega
    case inr.inl.inr.inr =>
      change A (r i) (z j)=A (l i) (z j)
      apply same; left; dsimp [l,r,z]; have := i.isLt; have := j.isLt; omega
    case inr.inr.inr.inl =>
      change A (z i) (r j)=A (z i) (l j)
      apply same; left; dsimp [l,r,z]; have := i.isLt; have := j.isLt; omega
    case inr.inr.inr.inr =>
      have h : i=j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
      subst j
      change A (z i) (z i) = (1:Matrix (Fin t) (Fin t) ℤ) i i
      simp [A,toep]
  have hdet : A.det=M.det := (Matrix.det_submatrix_equiv_self e A).symm.trans (congrArg Matrix.det phys)
  change 2 ∣ A.det → 4 ∣ A.det
  rw [hdet]
  exact paired_det C D V W

private theorem identity_unimodular (k : ℕ) (hk : 0 < k) :
    (toep (n:=4*k) (Equiv.refl _)).det.natAbs = 1 := by
  let entry (i j : ℕ) : ℤ :=
    if i = j then 1 else if i < j then (j : ℤ) - i else (i : ℤ) - j
  let row (n : ℕ) (f : ℕ → ℤ) (i : ℕ) : ℤ :=
    ∑ j ∈ range n, entry i j * f j
  have entry_diff₂ (i j : ℕ) :
      entry (i+2) j - 2 * entry (i+1) j + entry i j =
        (if j=i then 1 else 0) + (if j=i+2 then 1 else 0) := by
    unfold entry
    split_ifs <;> omega
  have row_diff₂ (n i : ℕ) (hi : i+2<n) (f : ℕ → ℤ) :
      row n f (i+2) - 2*row n f (i+1) + row n f i = f i + f (i+2) := by
    unfold row
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    calc
      _ = ∑ j ∈ range n, ((if j=i then f j else 0) + (if j=i+2 then f j else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        have h := congrArg (· * f j) (entry_diff₂ i j)
        split_ifs at h ⊢ <;> linear_combination h
      _ = _ := by simp [Finset.sum_add_distrib, (show i<n by omega), hi]
  let b (i : ℕ) : ℤ :=
    if i%4=1 then 1 else if i%4=3 then -1 else 0
  let h (i : ℕ) : ℤ :=
    if i%4=1 ∨ i%4=2 then -1 else 1
  have b_step (i : ℕ) : b i + b (i+2) = 0 := by
    unfold b
    split_ifs <;> omega
  have h_step (i : ℕ) : h i + h (i+2) = 0 := by
    unfold h
    split_ifs <;> omega
  have sums (k : ℕ) : (∑ i ∈ range (4*k), b i) = 0 ∧
      (∑ i ∈ range (4*k), h i) = 0 ∧ (∑ i ∈ range (4*k), (i : ℤ)*h i) = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨hb,hh,hw⟩ := ih
      simp only [Nat.mul_succ, Finset.sum_range_succ, hb, hh, hw]
      simp [b, h, Nat.add_mod]
      omega
  have row_zero (n : ℕ) (hn : 0<n) (f : ℕ → ℤ) :
      row n f 0 = f 0 + ∑ j ∈ range n, (j:ℤ)*f j := by
    unfold row
    calc
      _ = ∑ j ∈ range n, ((if j=0 then f 0 else 0) + (j:ℤ)*f j) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j=0
        · subst j; simp [entry]
        · simp [entry, hj, Ne.symm hj, Nat.pos_of_ne_zero hj]
      _ = _ := by simp [Finset.sum_add_distrib,hn]
  have row_diff₁ (n : ℕ) (hn : 1<n) (f : ℕ → ℤ) :
      row n f 1 - row n f 0 = f 0 + f 1 - ∑ j ∈ range n, f j := by
    unfold row
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ j ∈ range n, ((if j=0 then f 0 else 0) + (if j=1 then f 1 else 0) - f j) := by
        apply Finset.sum_congr rfl
        intro j _
        rcases j with _ | _ | j
        · simp [entry]
        · simp [entry]
        · simp [entry]; ring
      _ = _ := by simp [Finset.sum_sub_distrib,Finset.sum_add_distrib,hn, (show 0<n by omega)]
  let particular (y : ℕ → ℤ) : ℕ → ℤ := Nat.twoStepInduction (motive := fun _ => ℤ) 0 0 (fun i u _ => y (i+2) - 2*y (i+1) + y i - u)
  have particular_step (y : ℕ → ℤ) (i : ℕ) : particular y (i+2) = y (i+2) - 2*y (i+1) + y i - particular y i := by simp only [particular, Nat.twoStepInduction]
  have row_linear (n i : ℕ) (t u : ℤ) (x : ℕ → ℤ) :
      row n (fun j => x j + t*b j + u*h j) i =
         row n x i + t*row n b i + u*row n h i := by
    unfold row
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros
    ring
  have interpolate (k : ℕ) (hk : 0<k) (y : ℕ→ℤ) :
      ∃ x : ℕ→ℤ, ∀ i < 4*k, row (4*k) x i = y i := by
    let n := 4*k
    have hn : 1<n := by dsimp [n]; omega
    let t := y 1-y 0-(row n (particular y) 1-row n (particular y) 0)
    let u := y 0-row n (particular y) 0-t*row n b 0
    let x := fun j => particular y j+t*b j+u*h j
    have hs := sums k
    have H0 : row n h 0 = 1 := by
      rw [row_zero _ (by omega), show (∑ i ∈ range n, (i:ℤ)*h i)=0 from hs.2.2]
      rfl
    have Hd : row n h 1-row n h 0=0 := by
      rw [row_diff₁ _ hn, show (∑ i ∈ range n, h i)=0 from hs.2.1]
      rfl
    have Bd : row n b 1-row n b 0=1 := by
      rw [row_diff₁ _ hn, show (∑ i ∈ range n, b i)=0 from hs.1]
      rfl
    have hx0 : row n x 0 = y 0 := by
      dsimp only [x]
      rw [row_linear,H0]
      dsimp only [u]
      ring
    have hx1 : row n x 1 = y 1 := by
      dsimp only [x]
      rw [row_linear, (show row n h 1=1 from by omega),
          (show row n b 1=row n b 0+1 from by omega)]
      dsimp only [u,t]
      ring
    refine ⟨x, ?_⟩
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      rcases i with _ | _ | i
      · exact hx0
      · exact hx1
      · have d := row_diff₂ n i hi x
        have bi := b_step i
        have hhi := h_step i
        have e0 := ih i (by omega) (by omega)
        have e1 := ih (i+1) (by omega) (by omega)
        dsimp only [x] at d
        rw [particular_step] at d
        change row n x (i+2) - 2*row n x (i+1) + row n x i = _ at d
        change row n x i = _ at e0
        change row n x (i+1) = _ at e1
        change row n x (i+2) = _
        linear_combination d - e0 + 2*e1 + t*bi + u*hhi
  have entry_refl {n : ℕ} (i j : Fin n) :
      toep (Equiv.refl (Fin (n-1))) i j = entry i j := by
    change (if _ then _ else if _ : _ then _ else _) = _
    simp only [Equiv.refl_apply]
    unfold entry
    have hi := i.isLt
    have hj := j.isLt
    have habs := Int.natCast_natAbs ((i.val:ℤ)-j.val)
    by_cases h : 0 ≤ (i.val:ℤ)-j.val
    · rw [abs_of_nonneg h] at habs
      split_ifs <;> try omega
      rw [Nat.cast_sub (by omega : 1 ≤ ((i.val:ℤ)-j.val).natAbs), Nat.cast_one, habs]
      ring
    · rw [abs_of_neg (by omega : (i.val:ℤ)-j.val < 0)] at habs
      split_ifs <;> try omega
      rw [Nat.cast_sub (by omega : 1 ≤ ((i.val:ℤ)-j.val).natAbs), Nat.cast_one, habs]
      ring
  classical
  let M := toep (n:=4*k) (Equiv.refl _)
  have cols (j : Fin (4*k)) := interpolate k hk (fun i => if i=j.val then 1 else 0)
  choose col hcol using cols
  let N : Matrix (Fin (4*k)) (Fin (4*k)) ℤ := Matrix.of fun i j => col j i
  have inv : M*N = 1 := by
    ext i j
    change (∑ v : Fin (4*k), M i v * col j v) = _
    change (∑ v : Fin (4*k), toep (Equiv.refl _) i v * col j v) = _
    simp_rw [entry_refl]
    rw [Fin.sum_univ_eq_sum_range (fun v => entry i.val v * col j v)]
    rw [Matrix.one_apply]
    have hc := hcol j i.val i.isLt
    simpa only [row, Fin.ext_iff] using hc
  have unit : IsUnit M.det := IsUnit.of_mul_eq_one N.det (by rw [← Matrix.det_mul, inv, Matrix.det_one])
  exact Int.isUnit_iff_natAbs_eq.mp unit


open scoped Matrix

private theorem bordered {p : Type} [Fintype p] [DecidableEq p] (A : Matrix p p ℤ)
    (B : Matrix p (Fin 2) ℤ) (x : p → ℤ) (ha : A.det.natAbs=1)
    (hs : A.transpose=A) (hx : A.mulVec x=fun i=>B i 0)
    (h0 : (fun i=>B i 0) ⬝ᵥ x=1) (h1 : (fun i=>B i 1) ⬝ᵥ x= -2) :
    (fromBlocks A B B.transpose (Matrix.of fun (_ _ : Fin 2) => (1:ℤ))).det.natAbs=9 := by
  let _ : Invertible A := A.invertibleOfIsUnitDet (Int.isUnit_iff_natAbs_eq.mpr ha)
  have hi : ⅟A = A⁻¹ := rfl
  have hiT : (⅟A).transpose = ⅟A := by rw [hi,Matrix.transpose_nonsing_inv,hs]
  let P := B.transpose*⅟A*B
  have symm : P.transpose=P := by simp only [P,Matrix.transpose_mul,Matrix.transpose_transpose,hiT,Matrix.mul_assoc]
  have hcol (i : p) : (⅟A*B) i 0 = x i := by
    change (⅟A).mulVec (fun j=>B j 0) i = x i
    rw [← hx, Matrix.mulVec_mulVec, invOf_mul_self,Matrix.one_mulVec]
  have hp (j : Fin 2) : P j 0 = (fun i=>B i j) ⬝ᵥ x := by
    simp only [P,Matrix.mul_assoc,Matrix.mul_apply, Matrix.transpose_apply, ← hcol, dotProduct]
  have p0 : P 0 0=1 := (hp 0).trans h0
  have p1 : P 1 0= -2 := (hp 1).trans h1
  have p2 : P 0 1= -2 := by
    have e := congrArg (fun T : Matrix (Fin 2) (Fin 2) ℤ=>T 1 0) symm
    exact e.trans p1
  have hd := Matrix.det_fromBlocks₁₁ A B B.transpose (Matrix.of fun (_ _ : Fin 2) => (1:ℤ))
  rw [hd,Int.natAbs_mul,ha,one_mul]
  change (Matrix.det ((Matrix.of fun (_ _ : Fin 2) => (1:ℤ)) - P)).natAbs=9
  rw [Matrix.det_fin_two]
  simp [Matrix.sub_apply,p0,p1,p2]

private theorem sw_bound (k : ℕ) (hk : 0<k) :
    ∃ σ : Equiv.Perm (Fin (4*k+2-1)), (toep (n:=4*k+2) σ).det.natAbs=9 := by
  let N := 4*k
  have hN : 4 ≤ N := by dsimp [N]; omega
  let f (i j : ℕ) : ℤ := if i=j then 1 else if i<j then (j:ℤ)-i else (i:ℤ)-j
  let b (j : ℕ) : ℤ := if j%4=1 then 1 else if j%4=3 then -1 else 0
  have conv (q i : ℕ) : ∑ j ∈ range (4*q), f i j*b j =
      if i<4*q then (i:ℤ)-2*q else 2*q := by
    induction q with
    | zero => simp
    | succ q ih =>
      simp only [Nat.mul_succ,Finset.sum_range_succ,ih]
      simp [b,Nat.add_mod]
      unfold f
      split_ifs <;> omega
  have bsums (q : ℕ) : (∑ j ∈ range (4*q), b j) = 0 ∧
      (∑ j ∈ range (4*q), (j:ℤ)*b j) = -2*q := by
    induction q with
    | zero => simp
    | succ q ih =>
      simp only [Nat.mul_succ,Finset.sum_range_succ,ih.1,ih.2]
      simp [b,Nat.add_mod]
      omega
  let A := toep (n:=N) (Equiv.refl _)
  have dist {n : ℕ} (i j : Fin n) :
      toep (n:=n) (Equiv.refl _) i j = f i j := by
    change (if _ then _ else if _ : _ then _ else _) = _
    simp only [Equiv.refl_apply]
    unfold f
    have hi := i.isLt
    have hj := j.isLt
    have habs := Int.natCast_natAbs ((i.val:ℤ)-j.val)
    by_cases h : 0 ≤ (i.val:ℤ)-j.val
    · rw [abs_of_nonneg h] at habs
      split_ifs <;> try omega
      rw [Nat.cast_sub (by omega : 1 ≤ ((i.val:ℤ)-j.val).natAbs), Nat.cast_one, habs]
      ring
    · rw [abs_of_neg (by omega : (i.val:ℤ)-j.val < 0)] at habs
      split_ifs <;> try omega
      rw [Nat.cast_sub (by omega : 1 ≤ ((i.val:ℤ)-j.val).natAbs), Nat.cast_one, habs]
      ring
  let top : Fin (N+2-1) := ⟨N,by omega⟩
  let pen : Fin (N+2-1) := ⟨N-1,by omega⟩
  let σ := Equiv.swap pen top
  let g (d : ℕ) : ℤ := if d=0 then 1 else if d=N then N+1 else if d=N+1 then N else d
  have coeff (d : ℕ) (hd : d<N+2) :
      (if d=0 then 1 else if h : d-1<N+2-1 then ((σ ⟨d-1,h⟩).val+1 : ℤ) else 0)=g d := by
    dsimp [σ,Equiv.swap_apply_def,Fin.ext_iff,g,pen,top]
    split_ifs <;> try omega
    all_goals try simp only [Fin.mk.injEq] at *
    all_goals try omega
  have val (i j : Fin (N+2)) : toep σ i j = g (if i.val<j.val then j.val-i.val else i.val-j.val) := by
    have habs : ((i.val:ℤ)-j.val).natAbs = (if i.val<j.val then j.val-i.val else i.val-j.val) := by
      have h := Int.natCast_natAbs ((i.val:ℤ)-j.val)
      split_ifs with hij
      · rw [abs_of_neg (by omega)] at h; omega
      · rw [abs_of_nonneg (by omega)] at h; omega
    change (if _ then _ else if h : _ then _ else _) = _
    rw [habs]
    exact coeff _ (by split_ifs <;> have := i.isLt <;> have := j.isLt <;> omega)
  let u (i : ℕ) : ℤ := (N:ℤ)-i+(if i=0 then 1 else 0)
  let v (i : ℕ) : ℤ := (N:ℤ)+1-i-(if i=0 then 1 else 0)+(if i=1 then 1 else 0)
  let B : Matrix (Fin N) (Fin 2) ℤ := Matrix.of fun i j => if j=0 then u i else v i
  let Z : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun _ _ => 1
  let M := toep (n:=N+2) σ
  have blk : M.submatrix finSumFinEquiv finSumFinEquiv=Matrix.fromBlocks A B B.transpose Z := by
    ext (i|i) (j|j)
    · change M (Fin.castAdd 2 i) (Fin.castAdd 2 j) = A i j
      rw [show M = toep σ from rfl,val, show A i j = f i j from dist i j]
      simp only [Fin.val_castAdd]
      dsimp [f,g]
      have := i.isLt; have := j.isLt
      split_ifs <;> omega
    · change M (Fin.castAdd 2 i) (Fin.natAdd N j) = B i j
      rw [show M = toep σ from rfl,val]
      fin_cases j <;> simp [B,g,u,v] <;> have hi := i.isLt <;> split_ifs <;> omega
    · change M (Fin.natAdd N i) (Fin.castAdd 2 j) = B j i
      rw [show M = toep σ from rfl,val]
      fin_cases i <;> simp [B,g,u,v] <;> have hj := j.isLt <;> split_ifs <;> omega
    · change M (Fin.natAdd N i) (Fin.natAdd N j)=1
      rw [show M = toep σ from rfl,val]
      fin_cases i <;> fin_cases j <;> simp [g] <;> split_ifs <;> omega
  let x (j : ℕ) : ℤ := (if j=0 then 1 else 0) - 2*b j
  have muls (w : ℕ → ℤ) : (∑ j ∈ range N, w j*x j) = w 0 - 2*(∑ j ∈ range N,w j*b j) := by
    dsimp [x]
    simp only [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    congr 1
    · simp [mul_ite, show 0<N by omega]
    · apply Finset.sum_congr rfl; intros; ring
  have scalar (w : ℕ→ℤ) : (fun i : Fin N => w i) ⬝ᵥ (fun i => x i) =
      w 0 - 2*(∑ i ∈ range N, w i*b i) := by
    exact (Fin.sum_univ_eq_sum_range (fun j=>w j*x j) N).trans (muls w)
  have ax : A.mulVec (fun j=>x j) = fun i=>B i 0 := by
    funext i
    change (∑ j : Fin N, A i j*x j) = B i 0
    simp_rw [show ∀ j : Fin N, A i j=f i j from fun j=>dist i j]
    rw [Fin.sum_univ_eq_sum_range (fun j=>f i j*x j),muls]
    have c := conv k i
    rw [if_pos i.isLt] at c
    rw [show (∑ j ∈ range N, f i j*b j) = _ from c]
    simp [f,B,u]
    dsimp [N]
    split_ifs <;> omega
  have hu : (∑ j ∈ range N,u j*b j)=2*k := by
    dsimp [u]
    simp only [add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
    simp [show (∑ j ∈ range N,b j)=0 from (bsums k).1,
      show (∑ j ∈ range N,(j:ℤ)*b j)= -2*k from (bsums k).2,ite_mul,
      show 0<N by omega]
    rfl
  have hv : (∑ j ∈ range N,v j*b j)=2*k+1 := by
    dsimp [v]
    simp only [add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
    simp [show (∑ j ∈ range N,b j)=0 from (bsums k).1,
      show (∑ j ∈ range N,(j:ℤ)*b j)= -2*k from (bsums k).2,ite_mul,
      show 0<N by omega,show 1<N by omega]
    rfl
  have h0 : (fun i=>B i 0) ⬝ᵥ (fun i=>x i)=1 := by
    change (fun i : Fin N=>u i) ⬝ᵥ (fun i =>x i)=1
    rw [scalar u,hu]
    simp [u,N]; ring
  have h1 : (fun i=>B i 1) ⬝ᵥ (fun i=>x i)= -2 := by
    change (fun i : Fin N=>v i) ⬝ᵥ (fun i =>x i)= -2
    rw [scalar v,hv]
    simp [v,N]; ring
  have symm : A.transpose=A := by
    ext i j
    change toep (Equiv.refl _) j i=toep (Equiv.refl _) i j
    rw [dist,dist]
    dsimp [f]
    split_ifs <;> omega
  refine ⟨σ,?_⟩
  change M.det.natAbs=9
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv M,blk]
  exact bordered A B (fun j=>x j) (identity_unimodular k hk) symm ax h0 h1

/-- An integral right inverse certifies the three-cycle witness without enumerating permutations. -/
private theorem fifteen_unimodular : ∃ σ : Equiv.Perm (Fin (15-1)),
    (toep (n:=15) σ).det.natAbs=1 := by
  let σ : Equiv.Perm (Fin (15-1)) :=
    (Equiv.swap 11 12).trans (Equiv.swap 11 13)
  let N : Matrix (Fin 15) (Fin 15) ℤ := Matrix.of ![
    ![1,-4,-2,10,1,-10,-1,10,1,-10,-1,10,0,-5,1],
    ![-4,16,9,-42,-4,42,4,-42,-4,42,4,-42,0,22,-5],
    ![-2,9,-5,-11,6,11,-6,-11,6,11,-6,-11,8,0,0],
    ![10,-42,-11,95,-1,-94,1,94,-1,-94,1,94,-11,-42,10],
    ![1,-4,6,-1,-4,-1,5,1,-5,-1,5,1,-6,4,-1],
    ![-10,42,11,-94,-1,95,-1,-94,1,94,-1,-94,11,42,-10],
    ![-1,4,-6,1,5,-1,-4,-1,5,1,-5,-1,6,-4,1],
    ![10,-42,-11,94,1,-94,-1,95,-1,-94,1,94,-11,-42,10],
    ![1,-4,6,-1,-5,1,5,-1,-4,-1,5,1,-6,4,-1],
    ![-10,42,11,-94,-1,94,1,-94,-1,95,-1,-94,11,42,-10],
    ![-1,4,-6,1,5,-1,-5,1,5,-1,-4,-1,6,-4,1],
    ![10,-42,-11,94,1,-94,-1,94,1,-94,-1,95,-11,-42,10],
    ![0,0,8,-11,-6,11,6,-11,-6,11,6,-11,-5,9,-2],
    ![-5,22,0,-42,4,42,-4,-42,4,42,-4,-42,9,16,-4],
    ![1,-5,0,10,-1,-10,1,10,-1,-10,1,10,-2,-4,1]]

  have rightInverse : toep (n:=15) σ * N = 1 := by
    decide +kernel
  have unit : IsUnit (toep (n:=15) σ).det :=
    IsUnit.of_mul_eq_one N.det (by rw [← Matrix.det_mul, rightInverse, Matrix.det_one])
  exact ⟨σ, Int.isUnit_iff_natAbs_eq.mp unit⟩

private theorem least_of_unit {n m : ℕ} (hw : ∃ σ : Equiv.Perm (Fin (n-1)),
    (toep (n:=n) σ).det.natAbs=1) (hm : IsLeast {d : ℕ | ∃ σ : Equiv.Perm (Fin (n-1)),
      (toep (n:=n) σ).det ≠ 0 ∧ d = (toep σ).det.natAbs} m) : m=1 := by
  obtain ⟨σ, hσ⟩ := hw
  have nz : (toep (n:=n) σ).det ≠ 0 := by
    intro h
    simp [h] at hσ
  have le := hm.2 (show 1 ∈ _ from ⟨σ, nz, hσ.symm⟩)
  obtain ⟨_, hn, rfl⟩ := hm.1
  have hp := Int.natAbs_pos.mpr hn
  omega


private theorem small_3 : ∃ σ : Equiv.Perm (Fin (3-1)), (toep (n:=3) σ).det ∣ 3 := by
  let σ : Equiv.Perm (Fin (3-1)) := Equiv.refl _
  let N : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![
    ![0,-1,1],
    ![-3,3,-1],
    ![3,-1,0]]
  let B : Matrix (Fin 3) (Fin 3) ℤ :=
    (1:Matrix (Fin 3) (Fin 3) ℤ).updateRow 0 ![3,0,0]
  let U : Matrix (Fin 3) (Fin 3) ℤ :=
    (1:Matrix (Fin 3) (Fin 3) ℤ).updateRow 0 ![1,0,0]
  let D : Matrix (Fin 3) (Fin 3) ℤ :=
    Matrix.diagonal fun j => if j=0 then 3 else 1
  have f : toep (n:=3) σ * N = B := by decide +kernel
  have g : U * B = D := by decide +kernel
  have h : D.det=3 := by simp [D, Matrix.det_diagonal, Finset.prod_ite_eq']
  refine ⟨σ, U.det*N.det, ?_⟩
  calc
    (3:ℤ) = (U*(toep (n:=3) σ*N)).det := by rw [f,g,h]
    _ = _ := by rw [Matrix.det_mul,Matrix.det_mul]; ring

private theorem small_5 : ∃ σ : Equiv.Perm (Fin (5-1)), (toep (n:=5) σ).det ∣ 3 := by
  let σ : Equiv.Perm (Fin (5-1)) := Equiv.refl _
  let N : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of ![
    ![1,-1,1,1,-1],
    ![-3,2,-2,-1,2],
    ![2,-1,1,-1,0],
    ![3,-1,0,2,-2],
    ![-2,1,0,-1,1]]
  let B : Matrix (Fin 5) (Fin 5) ℤ :=
    (1:Matrix (Fin 5) (Fin 5) ℤ).updateRow 0 ![3,0,1,0,-1]
  let U : Matrix (Fin 5) (Fin 5) ℤ :=
    (1:Matrix (Fin 5) (Fin 5) ℤ).updateRow 0 ![1,0,-1,0,1]
  let D : Matrix (Fin 5) (Fin 5) ℤ :=
    Matrix.diagonal fun j => if j=0 then 3 else 1
  have f : toep (n:=5) σ * N = B := by decide +kernel
  have g : U * B = D := by decide +kernel
  have h : D.det=3 := by simp [D, Matrix.det_diagonal, Finset.prod_ite_eq']
  refine ⟨σ, U.det*N.det, ?_⟩
  calc
    (3:ℤ) = (U*(toep (n:=5) σ*N)).det := by rw [f,g,h]
    _ = _ := by rw [Matrix.det_mul,Matrix.det_mul]; ring

private theorem small_7 : ∃ σ : Equiv.Perm (Fin (7-1)), (toep (n:=7) σ).det ∣ 3 := by
  let σ : Equiv.Perm (Fin (7-1)) := Equiv.refl _
  let N : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of ![
    ![0,-3,1,0,-1,0,1],
    ![-1,7,-1,1,1,-1,-1],
    ![1,-3,0,-2,1,2,-1],
    ![1,-4,-1,1,-1,0,1],
    ![-1,3,1,0,0,-2,1],
    ![-1,4,1,0,-1,1,-1],
    ![1,-3,-1,0,1,0,0]]
  let B : Matrix (Fin 7) (Fin 7) ℤ :=
    (1:Matrix (Fin 7) (Fin 7) ℤ).updateRow 1 ![0,3,0,1,0,-1,0]
  let U : Matrix (Fin 7) (Fin 7) ℤ :=
    (1:Matrix (Fin 7) (Fin 7) ℤ).updateRow 1 ![0,1,0,-1,0,1,0]
  let D : Matrix (Fin 7) (Fin 7) ℤ :=
    Matrix.diagonal fun j => if j=1 then 3 else 1
  have f : toep (n:=7) σ * N = B := by decide +kernel
  have g : U * B = D := by decide +kernel
  have h : D.det=3 := by simp [D, Matrix.det_diagonal, Finset.prod_ite_eq']
  refine ⟨σ, U.det*N.det, ?_⟩
  calc
    (3:ℤ) = (U*(toep (n:=7) σ*N)).det := by rw [f,g,h]
    _ = _ := by rw [Matrix.det_mul,Matrix.det_mul]; ring

private theorem small_11 : ∃ σ : Equiv.Perm (Fin (11-1)), (toep (n:=11) σ).det ∣ 3 := by
  let σ : Equiv.Perm (Fin (11-1)) := (Equiv.swap 7 8).trans (Equiv.swap 7 9)
  let N : Matrix (Fin 11) (Fin 11) ℤ := Matrix.of ![
    ![-3,4,0,-8,1,8,-1,-8,2,3,-1],
    ![12,-16,1,30,-4,-30,4,30,-8,-10,3],
    ![0,1,-7,7,6,-7,-6,7,6,-8,2],
    ![-24,30,7,-67,-1,68,1,-68,7,30,-8],
    ![3,-4,6,-1,-4,-1,5,1,-6,4,-1],
    ![24,-30,-7,68,-1,-67,-1,68,-7,-30,8],
    ![-3,4,-6,1,5,-1,-4,-1,6,-4,1],
    ![-24,30,7,-68,1,68,-1,-67,7,30,-8],
    ![6,-8,6,7,-6,-7,6,7,-7,1,0],
    ![9,-10,-8,30,4,-30,-4,30,1,-16,4],
    ![-3,3,2,-8,-1,8,1,-8,0,4,-1]]
  let B : Matrix (Fin 11) (Fin 11) ℤ :=
    (1:Matrix (Fin 11) (Fin 11) ℤ).updateRow 0 ![3,0,0,0,0,0,0,0,0,0,0]
  let U : Matrix (Fin 11) (Fin 11) ℤ :=
    (1:Matrix (Fin 11) (Fin 11) ℤ).updateRow 0 ![1,0,0,0,0,0,0,0,0,0,0]
  let D : Matrix (Fin 11) (Fin 11) ℤ :=
    Matrix.diagonal fun j => if j=0 then 3 else 1
  have f : toep (n:=11) σ * N = B := by decide +kernel
  have g : U * B = D := by decide +kernel
  have h : D.det=3 := by simp [D, Matrix.det_diagonal, Finset.prod_ite_eq']
  refine ⟨σ, U.det*N.det, ?_⟩
  calc
    (3:ℤ) = (U*(toep (n:=11) σ*N)).det := by rw [f,g,h]
    _ = _ := by rw [Matrix.det_mul,Matrix.det_mul]; ring

private theorem small_19 : ∃ σ : Equiv.Perm (Fin (19-1)), (toep (n:=19) σ).det ∣ 3 := by
  let σ : Equiv.Perm (Fin (19-1)) := (Equiv.swap 15 16).trans (Equiv.swap 15 17)
  let N : Matrix (Fin 19) (Fin 19) ℤ := Matrix.of ![
    ![1,-1,-1,4,1,-4,-1,4,1,-4,-1,4,1,-4,-1,4,1,-2,0],
    ![-4,4,5,-18,-4,18,4,-18,-4,18,4,-18,-4,18,4,-18,-4,10,-1],
    ![-4,5,-7,-5,6,5,-6,-5,6,5,-6,-5,6,5,-6,-5,6,-4,2],
    ![12,-14,-1,41,-1,-40,1,40,-1,-40,1,40,-1,-40,1,40,-1,-14,0],
    ![3,-3,7,-1,-4,-1,5,1,-5,-1,5,1,-5,-1,5,1,-5,5,-2],
    ![-12,14,1,-40,-1,41,-1,-40,1,40,-1,-40,1,40,-1,-40,1,14,0],
    ![-3,3,-7,1,5,-1,-4,-1,5,1,-5,-1,5,1,-5,-1,5,-5,2],
    ![12,-14,-1,40,1,-40,-1,41,-1,-40,1,40,-1,-40,1,40,-1,-14,0],
    ![3,-3,7,-1,-5,1,5,-1,-4,-1,5,1,-5,-1,5,1,-5,5,-2],
    ![-12,14,1,-40,-1,40,1,-40,-1,41,-1,-40,1,40,-1,-40,1,14,0],
    ![-3,3,-7,1,5,-1,-5,1,5,-1,-4,-1,5,1,-5,-1,5,-5,2],
    ![12,-14,-1,40,1,-40,-1,40,1,-40,-1,41,-1,-40,1,40,-1,-14,0],
    ![3,-3,7,-1,-5,1,5,-1,-5,1,5,-1,-4,-1,5,1,-5,5,-2],
    ![-12,14,1,-40,-1,40,1,-40,-1,40,1,-40,-1,41,-1,-40,1,14,0],
    ![-3,3,-7,1,5,-1,-5,1,5,-1,-5,1,5,-1,-4,-1,5,-5,2],
    ![12,-14,-1,40,1,-40,-1,40,1,-40,-1,40,1,-40,-1,41,-1,-14,0],
    ![2,-2,8,-5,-6,5,6,-5,-6,5,6,-5,-6,5,6,-5,-5,7,-2],
    ![-7,9,-5,-18,4,18,-4,-18,4,18,-4,-18,4,18,-4,-18,4,3,1],
    ![1,-2,1,4,-1,-4,1,4,-1,-4,1,4,-1,-4,1,4,-1,-1,0]]
  let B : Matrix (Fin 19) (Fin 19) ℤ :=
    (1:Matrix (Fin 19) (Fin 19) ℤ).updateRow 0 ![3,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,-1]
  let U : Matrix (Fin 19) (Fin 19) ℤ :=
    (1:Matrix (Fin 19) (Fin 19) ℤ).updateRow 0 ![1,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,1]
  let D : Matrix (Fin 19) (Fin 19) ℤ :=
    Matrix.diagonal fun j => if j=0 then 3 else 1
  have f : toep (n:=19) σ * N = B := by decide +kernel
  have g : U * B = D := by decide +kernel
  have h : D.det=3 := by simp [D, Matrix.det_diagonal, Finset.prod_ite_eq']
  refine ⟨σ, U.det*N.det, ?_⟩
  calc
    (3:ℤ) = (U*(toep (n:=19) σ*N)).det := by rw [f,g,h]
    _ = _ := by rw [Matrix.det_mul,Matrix.det_mul]; ring

private theorem min_of_small {n m : ℕ} (hw : ∃ σ : Equiv.Perm (Fin (n-1)),
    (toep (n:=n) σ).det ∣ 3) (hm : IsLeast {d : ℕ | ∃ σ : Equiv.Perm (Fin (n-1)),
      (toep (n:=n) σ).det ≠ 0 ∧ d = (toep σ).det.natAbs} m) : Odd m := by
  obtain ⟨σ, hσ⟩ := hw
  have nz : (toep (n:=n) σ).det ≠ 0 := by intro hh; simp [hh] at hσ
  have le := hm.2 (show (toep σ).det.natAbs ∈ _ from ⟨σ,nz,rfl⟩)
  have hb := Nat.le_of_dvd (by decide : 0<(3:ℕ)) (Int.natAbs_dvd_natAbs.mpr hσ)
  obtain ⟨τ,hn,rfl⟩ := hm.1
  have hp := Int.natAbs_pos.mpr hn
  by_contra h
  have e := Nat.not_odd_iff_even.mp h
  have he : (2:ℤ) ∣ (toep (n:=n) τ).det :=
    Int.natAbs_dvd_natAbs.mp (show 2 ∣ (toep τ).det.natAbs from even_iff_two_dvd.mp e)
  have hd := Int.natAbs_dvd_natAbs.mpr (four_of_even τ he)
  change 4 ∣ (toep τ).det.natAbs at hd
  omega

/-- In the remaining odd dimensions, improve only positive multiples of four
strictly below the identity determinant. -/
def H1 : Prop := ∀ n : ℕ, 9 ≤ n → Odd n → n ≠ 11 → n ≠ 15 → n ≠ 19 →
  ∀ σ : Equiv.Perm (Fin (n-1)), (toep (n:=n) σ).det ≠ 0 → 4 ∣ (toep σ).det.natAbs →
    (toep σ).det.natAbs < 2*(n/4)+1 →
    ∃ τ : Equiv.Perm (Fin (n-1)), Odd (toep (n:=n) τ).det.natAbs ∧
      (toep τ).det.natAbs < (toep σ).det.natAbs

/-- In dimensions congruent to two modulo four, only absolute determinants 4 and 8
can compete with the explicit odd witness of magnitude 9. -/
def H2 : Prop := ∀ n : ℕ, 10 ≤ n → n % 4 = 2 →
  ∀ σ : Equiv.Perm (Fin (n-1)), ((toep (n:=n) σ).det.natAbs=4 ∨ (toep σ).det.natAbs=8) →
    ∃ τ : Equiv.Perm (Fin (n-1)), Odd (toep (n:=n) τ).det.natAbs ∧
      (toep τ).det.natAbs < (toep σ).det.natAbs

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a374242.main := by
  intro h1 h2 n hn m hm
  by_cases hv : n % 4 = 0
  · obtain ⟨k, rfl⟩ : 4 ∣ n := Nat.dvd_of_mod_eq_zero hv
    have hk : 0<k := by omega
    have he := least_of_unit ⟨Equiv.refl _, identity_unimodular k hk⟩ hm
    rw [he]
    decide
  by_cases hf : n=15
  · subst n
    rw [least_of_unit fifteen_unimodular hm]
    decide
  by_cases hs : n=3 ∨ n=5 ∨ n=7 ∨ n=11 ∨ n=19
  · rcases hs with rfl|rfl|rfl|rfl|rfl
    · exact min_of_small small_3 hm
    · exact min_of_small small_5 hm
    · exact min_of_small small_7 hm
    · exact min_of_small small_11 hm
    · exact min_of_small small_19 hm
  obtain ⟨σ, hσ, rfl⟩ := hm.1
  by_contra ho
  have he := Nat.not_odd_iff_even.mp ho
  have evenDet : (2:ℤ) ∣ (toep (n:=n) σ).det :=
    Int.natAbs_dvd_natAbs.mp (show 2 ∣ (toep σ).det.natAbs from even_iff_two_dvd.mp he)
  have d4 := Int.natAbs_dvd_natAbs.mpr (four_of_even σ evenDet)
  change 4 ∣ (toep σ).det.natAbs at d4
  have hc : ∃ τ : Equiv.Perm (Fin (n-1)), Odd (toep (n:=n) τ).det.natAbs ∧
      (toep τ).det.natAbs < (toep σ).det.natAbs := by
    by_cases hp : Odd n
    · by_cases hlt : (toep σ).det.natAbs < 2*(n/4)+1
      · obtain ⟨a,ha⟩ := hp
        exact h1 n (by omega) ⟨a,ha⟩ (by omega) hf (by omega) σ hσ d4 hlt
      · refine ⟨Equiv.refl _, ?_, ?_⟩ <;> rw [OMA.A374242.Natural.identity_odd_formula n hp]
        · exact ⟨n/4, rfl⟩
        · omega
    · obtain ⟨a,ha⟩ := Nat.not_odd_iff_even.mp hp
      obtain ⟨k,hk,rfl⟩ : ∃ k, 0<k ∧ n=4*k+2 := ⟨n/4,by omega,by omega⟩
      by_cases hlt : (toep σ).det.natAbs<9
      · have pos := Int.natAbs_pos.mpr hσ
        have hlen : 10 ≤ 4*k+2 := by
          by_contra h
          obtain rfl : k=1 := by omega
          have low := OMA.S_oeis_a374242.Finite.six_lower σ hσ
          omega
        exact h2 _ hlen (by omega) σ (by omega)
      · obtain ⟨τ,hτ⟩ := sw_bound k hk
        refine ⟨τ, ?_, ?_⟩ <;> rw [hτ]
        · decide
        · omega
  obtain ⟨τ,hodd,hlt⟩ := hc
  have hnz : (toep (n:=n) τ).det ≠ 0 := by
    intro hh
    simp [hh] at hodd
  have := hm.2 (show (toep τ).det.natAbs ∈ _ from ⟨τ, hnz, rfl⟩)
  omega

end OMA.R_oeis_a374242_R1
