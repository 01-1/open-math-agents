import OMAStatements.S_oeis_a096135
import Mathlib

/-! STATUS: PARTIAL. Divisible permutations of Murthy's triangular rows (OEIS A096135).
The equal-width construction combines prime-power offsets and a cyclic residue ordering.
A two-entry suffix handles every index supported on 2 and 5, and all mixed rows below
1024 have explicit verified permutations. In the remaining rows adjacent majority-width
swaps act in multiples of gcd(n,10^d-1). When it divides nine the residual condition
is automatic. Otherwise a pair straddling the other width supplies a second correction.
The complete mathematical argument is at
https://github.com/Mapika/open-math-agents/blob/8039a71ff4d992b6e4b7388525803659814e7617/research/triangular-concatenations/mixed.md -/

namespace MurthyAlgebra
open Finset

private def G {R : Type*} [CommSemiring R] (b : R) (n : ℕ) : R :=
  ∑ i ∈ range n, b^i

private def W {R : Type*} [CommSemiring R] (b : R) (n : ℕ) : R :=
  ∑ i ∈ range n, (i:R)*b^i

private theorem G_add {R : Type*} [CommSemiring R] (b : R) (m n : ℕ) :
    G b (m+n) = G b m + b^m*G b n := by
  simp [G, sum_range_add, pow_add, mul_sum]

private theorem W_add {R : Type*} [CommSemiring R] (b : R) (m n : ℕ) :
    W b (m+n) = W b m + b^m*((m:R)*G b n+W b n) := by
  simp only [W, G, sum_range_add, pow_add, Nat.cast_add, mul_add, mul_sum, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intros
  ring

private theorem geom_blocks {R : Type*} [CommSemiring R] (b : R) (p m : ℕ) :
    G b (p*m) = G b p * G (b^p) m ∧
    W b (p*m) = W b p * G (b^p) m + (p:R)*G b p * W (b^p) m := by
  induction m with
  | zero => simp [G,W]
  | succ m ih =>
    rw [Nat.mul_succ, G_add, W_add, ih.1, ih.2]
    simp only [G, W, sum_range_succ, Nat.cast_mul, ← pow_mul]
    constructor <;> ring

private theorem prime_block (p B : ℕ) (h : B ≡ 1 [MOD p]) (ho : Odd p) :
    p ∣ G B p ∧ p ∣ W B p := by
  have s : G B p ≡ ∑ _i ∈ range p, 1 [MOD p] :=
    Nat.ModEq.sum (fun i _ => by simpa using h.pow i)
  have w : W B p ≡ ∑ i ∈ range p, i [MOD p] :=
    Nat.ModEq.sum (fun i _ => by simpa using (h.pow i).mul_left i)
  constructor
  · apply Nat.modEq_zero_iff_dvd.mp
    exact (show G B p ≡ p [MOD p] by simpa using s).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
  · apply Nat.modEq_zero_iff_dvd.mp
    apply w.trans
    apply Nat.modEq_zero_iff_dvd.mpr
    rcases ho with ⟨k,hk⟩
    rw [sum_range_id, show p-1=2*k by omega, ← Nat.mul_assoc, Nat.mul_right_comm p 2 k]
    simp

private theorem vanishes (p B n a : ℕ) (h : B ≡ 1 [MOD p]) (ho : Odd p)
    (hd : p^a ∣ n) : p^a ∣ G B n ∧ p^a ∣ W B n := by
  induction a generalizing B n with
  | zero => simp
  | succ a ih =>
    obtain ⟨k,rfl⟩ := hd
    rw [pow_succ',Nat.mul_assoc]
    obtain ⟨sg,sw⟩ := prime_block p B h ho
    obtain ⟨ig,iw⟩ := ih (B^p) (p^a*k) (by simpa using h.pow p) (dvd_mul_right ..)
    obtain ⟨g,w⟩ := geom_blocks B p (p^a*k)
    rw [g,w]
    exact ⟨Nat.mul_dvd_mul sg ig, dvd_add (Nat.mul_dvd_mul sw ig)
      (Nat.mul_dvd_mul (dvd_mul_right ..) iw)⟩

private theorem tel {R : Type*} [CommRing R] (b : R) (n : ℕ) :
    (b-1)*W b n = (n:R)*b^n-b*G b n := by
  induction n with
  | zero => simp [G,W]
  | succ n ih =>
    have hg : G b (n+1) = G b n+b^n := sum_range_succ ..
    have hw : W b (n+1) = W b n+(n:R)*b^n := sum_range_succ ..
    rw [hg,hw,mul_add,ih,pow_succ,Nat.cast_succ]
    ring

@[simp] private theorem map_G {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (b : R) (n : ℕ) : f (G b n) = G (f b) n := by simp [G]
@[simp] private theorem map_W {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (b : R) (n : ℕ) : f (W b n) = W (f b) n := by simp [W]

private theorem at_prime (n B p a : ℕ) (hB : 0<B) (he : Even B)
    (hp : p.Prime) (hd : p^a ∣ n) :
    ∃ c : ZMod (p^a), W (B:ZMod (p^a)) n + c*G (B:ZMod (p^a)) n = 0 := by
  by_cases hb : p ∣ B-1
  · have hcon : B ≡ 1 [MOD p] := by
      obtain ⟨v,hv⟩ := hb
      rw [show B = p*v+1 by omega]
      exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right p v)).add_right 1
    have ho : Odd p := hp.odd_of_ne_two (by
      rintro rfl
      rcases he with ⟨k,hk⟩
      obtain ⟨v,hv⟩ := hb
      omega)
    obtain ⟨hg,hw⟩ := vanishes p B n a hcon ho hd
    refine ⟨0,?_⟩
    simpa [W] using (ZMod.natCast_eq_zero_iff _ _).mpr hw
  · have hc : (B-1).Coprime (p^a) := (hp.coprime_iff_not_dvd.mpr hb).symm.pow_right _
    have hu : IsUnit ((B:ZMod (p^a))-1) := by
      simpa [Nat.cast_sub (show 1≤B by omega)] using (ZMod.isUnit_iff_coprime _ _).mpr hc
    obtain ⟨v,hv⟩ := hu
    refine ⟨↑(v⁻¹)*(B:ZMod (p^a)),?_⟩
    apply v.isUnit.mul_right_inj.mp
    rw [mul_zero,mul_add,show (v:ZMod (p^a))*W (B:ZMod (p^a)) n = _ from hv ▸ tel (B:ZMod (p^a)) n]
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd]
    simp [← mul_assoc]

/-- A single offset annihilates the positional sum of all residues in any positive even base. -/
theorem exists_offset (n B : ℕ) (hn : 0<n) (hB : 0<B) (he : Even B) :
    ∃ c : ℕ, n ∣ ∑ i ∈ range n, (i+c)*B^i := by
  classical
  let _ : NeZero n := ⟨by omega⟩
  let e := ZMod.equivPi n (by omega)
  have loc (p : n.primeFactors) := at_prime n B p (n.factorization p) hB he
    (Nat.prime_of_mem_primeFactors p.property) (Nat.ordProj_dvd ..)
  choose f own using loc
  let c := e.symm f
  have global : W (B:ZMod n) n + c * G (B:ZMod n) n = 0 := by
    apply e.injective
    ext p
    let proj := (Pi.evalRingHom _ p).comp e.toRingHom
    change proj (W (B:ZMod n) n + c * G (B:ZMod n) n) = proj 0
    have hc : proj c = f p := congrFun (e.apply_symm_apply f) p
    simpa only [map_add, map_mul, map_G, map_W, map_natCast, hc, map_zero] using
      (show W (B:ZMod _) n + f p*G (B:ZMod _) n = 0 from own p)
  refine ⟨c.val,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  simpa [W,G,add_mul,sum_add_distrib,mul_sum] using global

end MurthyAlgebra

namespace MurthyRows
open scoped Fin.NatCast
open Finset OMA.S_oeis_a096135

private theorem fold_weight {n w : ℕ} (f : Fin n → ℕ)
    (hw : ∀ i, (Nat.digits 10 (f i)).length = w) (acc : ℕ) :
    ((List.ofFn f).reverse.foldl (fun a x : ℕ => a*10^(Nat.digits 10 x).length+x) acc) =
      acc*(10^w)^n + ∑ i, f i*(10^w)^i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.reverse_cons,List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil,hw]
    rw [ih (fun i : Fin n => f i.succ) (fun i => hw _),Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,
      ←Nat.mul_assoc,←Finset.sum_mul]
    ring

/-- An actual permutation of the source row whose concatenation is divisible by its index. -/
theorem equal_width (n w : ℕ) (hn : 0 < n)
    (hw : ∀ x ∈ rowNums n, (Nat.digits 10 x).length = w) :
    ∃ l : List ℕ, l.Perm (rowNums n) ∧ n ∣ concatNum l := by
  classical
  let _ : NeZero n := ⟨by omega⟩
  let A := tri (n-1)+1
  let f (i : Fin n) := A + i.val
  have list_eq : List.ofFn f = rowNums n := by
    apply List.ext_getElem
    · simp [rowNums]
    · intro i hl hr
      simp [rowNums,f,A]
  have inrow (i : Fin n) : f i ∈ rowNums n := by
    rw [←list_eq]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  have pos : 0 < w := by
    rw [←hw (f 0) (inrow 0),Nat.length_digits 10 (f 0) (by decide) (by simp [f,A])]
    omega
  let B := 10^w
  have eb : Even B := Even.pow_of_ne_zero (by decide : Even 10) (by omega)
  obtain ⟨c,hc⟩ := MurthyAlgebra.exists_offset n B hn (by dsimp [B]; positivity) eb
  let σ : Equiv.Perm (Fin n) := Equiv.addRight ((c : Fin n) - (A : Fin n))
  let g : Fin n → ℕ := f ∘ σ
  have congr (i : Fin n) : g i ≡ i.val+c [MOD n] := by
    have castEq : (g i : Fin n) = ((i.val+c : ℕ) : Fin n) := by
      simp [g,f,σ]
      abel
    have e := congrArg Fin.val castEq
    simpa only [Nat.ModEq,Fin.val_natCast] using e
  refine ⟨(List.ofFn g).reverse,(List.reverse_perm _).trans ?_,?_⟩
  · rw [←list_eq]
    exact σ.ofFn_comp_perm f
  · change n ∣ (List.ofFn g).reverse.foldl _ 0
    rw [fold_weight g (fun i => hw _ (inrow (σ i))) 0,zero_mul,zero_add]
    apply Nat.modEq_zero_iff_dvd.mp
    apply (Nat.ModEq.sum (s:=univ) (fun i _ => (congr i).mul_right (B^i.val))).trans
    rw [Fin.sum_univ_eq_sum_range (fun i => (i+c)*B^i) n]
    exact Nat.modEq_zero_iff_dvd.mpr hc

end MurthyRows

open OMA.S_oeis_a096135
namespace MurthyRows

private def HasOrdering (n : ℕ) : Prop :=
  ∃ l : List ℕ, l.Perm (rowNums n) ∧ n ∣ concatNum l

private theorem zeroRow : row 0 = [] := by decide

theorem chosen_perm (n : ℕ) (h : HasOrdering n) : (row n).Perm (rowNums n) := by
  obtain ⟨l,hl,hd⟩ := h
  have hm : l ∈ candidates n := by simpa [candidates,List.mem_permutations'] using And.intro hl hd
  cases he : (candidates n).argmin concatNum with
  | none => simp [List.argmin_eq_none.mp he] at hm
  | some v =>
    have hv : v ∈ candidates n := List.argmin_mem (by simp [he] : v ∈ (candidates n).argmin concatNum)
    simpa [row,he] using List.mem_permutations'.mp (List.mem_filter.mp hv).1

theorem flatten_positive (H : ∀ n : ℕ, 0 < n → HasOrdering n) :
    type_of% @OMA.S_oeis_a096135.main := by
  intro k hk
  have perm (n : ℕ) : (row n).Perm (rowNums n) := by
    cases n with
    | zero => simp [zeroRow, rowNums]
    | succ n => exact chosen_perm _ (H _ (by omega))
  have lengths (n : ℕ) : (row n).length = n := by simpa [rowNums] using (perm n).length_eq
  have hbound : k-1 < ((List.range (k+1)).flatMap row).length := by
    rw [List.range_succ, List.flatMap_append]
    simp [lengths]
    omega
  rw [a, List.getD_eq_getElem _ _ hbound]
  intro hz
  have hm := List.getElem_mem hbound
  rw [hz] at hm
  obtain ⟨n,_,hn⟩ := List.mem_flatMap.1 hm
  obtain ⟨i,_,hi⟩ := List.mem_range'.1 ((perm n).mem_iff.mp hn)
  omega
end MurthyRows

namespace MurthyRows
open scoped Fin.NatCast
open OMA.S_oeis_a096135

private theorem residue_in_interval (lo len a b : ℕ) (ha : 0<a) (h : a≤len) (_hb : b<a) :
    ∃ z ∈ List.range' lo len, z ≡ b [MOD a] := by
  let _ : NeZero a := ⟨by omega⟩
  let j : Fin a := (b : Fin a) - (lo : Fin a)
  refine ⟨lo+j.val,List.mem_range'.mpr ⟨j.val,j.isLt.trans_le h,by simp⟩,?_⟩
  have eq : ((lo+j.val : ℕ) : Fin a) = (b : Fin a) := by simp [j]
  simpa only [Nat.ModEq,Fin.val_natCast] using congrArg Fin.val eq

/-- In any interval of at least a consecutive integers choose two distinct entries
giving the required residues for the last and penultimate positions. -/
theorem suffix_entries (lo len a p : ℕ) (ha : 0<a) (hp : 1<p) (dv : p ∣ a) (h : a≤len) :
    ∃ z ∈ List.range' lo len, ∃ y ∈ List.range' lo len, y≠z ∧ a ∣ z ∧ a/p ∣ y := by
  have pa := Nat.le_of_dvd ha dv
  have pd : 0 < a/p := Nat.div_pos pa (by omega)
  have lt : a/p < a := Nat.div_lt_self ha hp
  obtain ⟨z,hz,ez⟩ := residue_in_interval lo len a 0 ha h ha
  obtain ⟨y,hy,ey⟩ := residue_in_interval lo len a (a/p) ha h lt
  have ydv : a/p ∣ y := by
    have ymod := ey.of_dvd (Nat.div_dvd_of_dvd dv)
    exact Nat.modEq_zero_iff_dvd.mp (ymod.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  refine ⟨z,hz,y,hy,?_,Nat.modEq_zero_iff_dvd.mp ez,ydv⟩
  intro eq
  have bad := ey.symm.trans (eq ▸ ez)
  have impossible := Nat.modEq_zero_iff_dvd.mp bad
  exact (not_le.mpr lt) (Nat.le_of_dvd pd impossible)

private theorem exp_bound (j : ℕ) : 2*10^(j+2) ≤ 16^(j+2) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show j+1+2=(j+2)+1 by omega,pow_succ 10 (j+2),pow_succ 16 (j+2)]
    omega

/-- Each row entry contains enough decimal digits to erase the full 2,5-part
of the row modulus after two suffix entries. -/
theorem width_bound {n x : ℕ} (hx : x ∈ rowNums n) : n ≤ 4^(Nat.digits 10 x).length := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ j =>
    obtain ⟨i,hi,eq⟩ := List.mem_range'.mp hx
    simp [tri] at eq
    let w := (Nat.digits 10 x).length
    have xb : x < 10^w := Nat.lt_base_pow_length_digits (by decide : 1<10)
    have prod : j*(j+1) < 2*x := by omega
    have pos : 0<w := by
      dsimp [w]; rw [Nat.length_digits 10 x (by decide) (by omega)]; omega
    change j+1 ≤ 4^w
    by_cases small : w=1
    · rw [small,pow_one]
      rw [small,pow_one] at xb
      by_contra! bad
      have := Nat.mul_le_mul (show 4≤j by omega) (show 5≤j+1 by omega)
      omega
    · obtain ⟨d,ed⟩ : ∃ d, w=d+2 := ⟨w-2,by omega⟩
      have limit : 2*10^w ≤ 4^w*4^w := by
        rw [←Nat.mul_pow,ed]; exact exp_bound _
      by_contra! bad
      have cmp := Nat.mul_le_mul (show 4^w≤j by omega) (show 4^w≤j+1 by omega)
      omega

private theorem divisor_digits {α β n y z : ℕ} (hn : 2^α*5^β ∣ n) (npos : 0<n)
    (hy : y ∈ rowNums n) (hz : z ∈ rowNums n) :
    2^α*5^β ∣ 10^((Nat.digits 10 y).length+(Nat.digits 10 z).length) := by
  let w := min (Nat.digits 10 y).length (Nat.digits 10 z).length
  have nw : n ≤ 4^w := by
    rcases le_total (Nat.digits 10 y).length (Nat.digits 10 z).length with h|h
    · simpa [w,min_eq_left h] using width_bound hy
    · simpa [w,min_eq_right h] using width_bound hz
  have num : 2^α*5^β ≤ n := Nat.le_of_dvd npos hn
  have pw : 4^w=2^(2*w) := by rw [pow_mul]; rfl
  rw [pw] at nw
  have ea : α ≤ 2*w := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans (num.trans nw))
  have eb : β ≤ 2*w := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    ((Nat.pow_le_pow_left (by decide : 2≤5) _).trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans (num.trans nw)))
  have yw : w ≤ (Nat.digits 10 y).length := min_le_left _ _
  have zw : w ≤ (Nat.digits 10 z).length := min_le_right _ _
  have ha : α ≤ (Nat.digits 10 y).length + (Nat.digits 10 z).length := by omega
  have hb : β ≤ (Nat.digits 10 y).length + (Nat.digits 10 z).length := by omega
  exact (mul_pow 2 5 _).symm ▸ Nat.mul_dvd_mul (Nat.pow_dvd_pow _ ha) (Nat.pow_dvd_pow _ hb)

/-- The two prescribed final values kill the full 2,5-part, for every prefix. -/
theorem suffix_divides {n α β p y z : ℕ} (hn : 0<n) (component : 2^α*5^β ∣ n)
    (hp : p ∣ 10) (pa : p ∣ 2^α*5^β) (hy : y ∈ rowNums n) (hz : z ∈ rowNums n)
    (yd : (2^α*5^β)/p ∣ y) (zd : 2^α*5^β ∣ z) (l : List ℕ) :
    2^α*5^β ∣ concatNum (l ++ [y,z]) := by
  have yz := divisor_digits component hn hy hz
  obtain ⟨i,hi,eq⟩ := List.mem_range'.mp hz
  have wpos : 0 < (Nat.digits 10 z).length := by
    rw [Nat.length_digits 10 z (by decide) (by omega)]; omega
  have az : p ∣ 10^(Nat.digits 10 z).length := hp.trans (dvd_pow_self 10 (by omega))
  have yd' := Nat.mul_dvd_mul yd az
  rw [Nat.div_mul_cancel pa] at yd'
  unfold concatNum
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
  rw [Nat.add_mul,Nat.mul_assoc,←pow_add]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right yz _) yd') zd

/-- Every row indexed by a positive 2,5-smooth integer has a divisible ordering,
including those meeting a power of ten. -/
theorem smooth_row {n : ℕ} (α β : ℕ) (idx : n = 2^α*5^β) :
    ∃ l : List ℕ, l.Perm (rowNums n) ∧ n ∣ concatNum l := by
  by_cases one : n=1
  · exact ⟨rowNums n,List.Perm.refl _,one ▸ one_dvd _⟩
  have hn : 0<n := by rw [idx]; positivity
  obtain ⟨p,hp,div,ten⟩ : ∃ p : ℕ, 1<p ∧ p∣n ∧ p∣10 := by
    by_cases small : α=0
    · have big : β≠0 := by rintro rfl; simp_all
      exact ⟨5,by decide,by simp [idx,small,big],by decide⟩
    · exact ⟨2,by decide,by rw [idx]; exact dvd_mul_of_dvd_left (dvd_pow_self 2 small) _,by decide⟩
  obtain ⟨z,hz,y,hy,ne,dz,dy⟩ := suffix_entries (tri (n-1)+1) n n p hn hp div (le_refl _)
  change z ∈ rowNums n at hz
  change y ∈ rowNums n at hy
  let r := ((rowNums n).erase z).erase y
  have hy' : y ∈ (rowNums n).erase z := (List.mem_erase_of_ne ne).2 hy
  have perm : (z :: y :: r).Perm (rowNums n) :=
    ((List.perm_cons_erase hy').symm.cons z).trans (List.perm_cons_erase hz).symm
  refine ⟨r.reverse ++ [y,z],?_,?_⟩
  · simpa using (List.reverse_perm (z::y::r)).trans perm
  · have h := suffix_divides (n:=n) (α:=α) (β:=β) hn (by rw [←idx]) ten (idx ▸ div) hy hz
      (idx ▸ dy) (idx ▸ dz) r.reverse
    simpa only [←idx] using h

end MurthyRows

open OMA.S_oeis_a096135
namespace MurthyRows

private def start (n : ℕ) := tri (n-1)+1
private def last (n : ℕ) := start n + n - 1

private theorem uniform_ends (n : ℕ) (hn : 0 < n)
    (h : Nat.log 10 (start n) = Nat.log 10 (last n)) : HasOrdering n := by
  apply equal_width n (Nat.log 10 (start n)+1) hn
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp hx
  have lo : start n ≤ tri (n-1)+1+1*i := by simp [start]
  have up : tri (n-1)+1+1*i ≤ last n := by dsimp [last,start]; omega
  rw [Nat.length_digits _ _ (by decide) (by omega)]
  have l := Nat.log_mono_right (b:=10) lo
  have u := Nat.log_mono_right (b:=10) up
  omega

private theorem small_range : ∀ k : Fin 1024, let n := k.val
    Nat.log 10 (start n) = Nat.log 10 (last n) ∨ n=4 ∨ n=14 ∨ n=45 ∨ n=141 ∨ n=447 := by
  decide +kernel

private def exchange (n j : ℕ) := (List.range n).map (fun i =>
  start n + (if i=0 then j else if i=j then 0 else i))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem small_special (n : ℕ) (hs : n=4 ∨ n=14 ∨ n=45 ∨ n=141 ∨ n=447) :
    HasOrdering n := by
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · exact ⟨[7,9,10,8],by decide +kernel,by decide +kernel⟩
  · exact ⟨[95,97,100,101,104,105,102,92,94,103,93,99,96,98],by decide +kernel,by decide +kernel⟩
  · exact ⟨rowNums 45,List.Perm.refl _,by decide +kernel⟩
  · exact ⟨exchange 141 4,by decide +kernel,by decide +kernel⟩
  · exact ⟨exchange 447 8,by decide +kernel,by decide +kernel⟩

theorem small_rows (n : ℕ) (hn : 0 < n) (hsmall : n<1024) : HasOrdering n := by
  rcases small_range ⟨n,hsmall⟩ with h | h
  · exact uniform_ends n hn h
  · exact small_special n h
end MurthyRows

namespace OMA.R_oeis_a096135_R1
open OMA.S_oeis_a096135

def H1 : Prop := ∀ n : ℕ, 1024 ≤ n →
    (¬ ∃ α β : ℕ, n = 2^α * 5^β) →
    (¬ ∃ w : ℕ, ∀ x ∈ rowNums n, (Nat.digits 10 x).length = w) →
    let w := (Nat.digits 10 (tri (n-1)+1)).length
    let count := (rowNums n).countP (fun x => decide ((Nat.digits 10 x).length = w))
    let d := if n ≤ 2*count then w else w+1
    (Nat.gcd n (10^d-1) ∣ 9) →
      ∃ l : List ℕ, l.Perm (rowNums n) ∧ n ∣ concatNum l

def H2 : Prop := ∀ n : ℕ, 1024 ≤ n →
    (¬ ∃ α β : ℕ, n = 2^α * 5^β) →
    (¬ ∃ w : ℕ, ∀ x ∈ rowNums n, (Nat.digits 10 x).length = w) →
    let w := (Nat.digits 10 (tri (n-1)+1)).length
    let count := (rowNums n).countP (fun x => decide ((Nat.digits 10 x).length = w))
    let d := if n ≤ 2*count then w else w+1
    (¬ Nat.gcd n (10^d-1) ∣ 9) →
      ∃ l : List ℕ, l.Perm (rowNums n) ∧ n ∣ concatNum l

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a096135.main := by
  intro h1 h2
  apply MurthyRows.flatten_positive
  intro n hn
  by_cases hs : n < 1024
  · exact MurthyRows.small_rows n hn hs
  by_cases smooth : ∃ α β : ℕ, n = 2^α*5^β
  · obtain ⟨α,β,eq⟩ := smooth
    exact MurthyRows.smooth_row α β eq
  by_cases uniform : ∃ w : ℕ, ∀ x ∈ rowNums n, (Nat.digits 10 x).length = w
  · obtain ⟨w,hw⟩ := uniform
    exact MurthyRows.equal_width n w hn hw
  have left := h1 n (by omega) smooth uniform
  have right := h2 n (by omega) smooth uniform
  exact Classical.byCases left right

end OMA.R_oeis_a096135_R1
