import OMAStatements.S_mo_315313

/-!
# A collision for split primes in ℚ(√3)
Original question by Sudharsan Rajendiran, MathOverflow 315313.
Every prime in the two split residue classes admits two explicit triples
from a representative of the real quadratic norm. H1 and H2 are the two
remaining residue classes.
-/

namespace TripleCollisions

theorem exists_sq_three {p : ℕ} (hp : p.Prime) (h : 11 < p)
    (hr : p % 12 = 1 ∨ p % 12 = 11) : ∃ r : ZMod p, r^2 = 3 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hs : IsSquare ((3 : ℕ) : ZMod p) := by
    rcases hr with h₁ | h₁₁
    · apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
        (p:=p) (q:=3) (by rw [← Nat.mod_mod_of_dvd p (show 4 ∣ 12 by decide), h₁]) (by decide)).2
      rw [← ZMod.natCast_mod p 3, ← Nat.mod_mod_of_dvd p (show 3 ∣ 12 by decide), h₁]
      exact ⟨1, by decide⟩
    · apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three
        (p:=p) (q:=3) (by rw [← Nat.mod_mod_of_dvd p (show 4 ∣ 12 by decide), h₁₁]) (by decide) (by omega)).2
      rw [← ZMod.natCast_mod p 3, ← Nat.mod_mod_of_dvd p (show 3 ∣ 12 by decide), h₁₁]
      rintro ⟨r, hr⟩
      fin_cases r <;> revert hr <;> decide
  obtain ⟨r,hr⟩ := hs
  exact ⟨r, by simpa [pow_two] using hr.symm⟩

end TripleCollisions

/-! A rectangle of residues gives a short nonzero multiple of p in the real quadratic norm. -/
namespace Norm3

private theorem anisotropic {x y : ℤ} (eq : x^2-3*y^2=0) : x=0 ∧ y=0 := by
  by_cases zero : y=0
  · subst y
    simp at eq
    exact ⟨eq,rfl⟩
  · have val : x^2=3*y^2 := by omega
    have rat : (x:ℚ)^2=3*(y:ℚ)^2 := by exact_mod_cast val
    have yn : (y:ℚ)≠0 := by exact_mod_cast zero
    have root : ((x:ℚ)/(y:ℚ))^2=3 := by
      rw [div_pow]
      exact (div_eq_iff (pow_ne_zero _ yn)).mpr rat
    have no : ¬IsSquare (3:ℚ) := by norm_num
    exact (no ⟨(x:ℚ)/(y:ℚ),by simpa [pow_two] using root.symm⟩).elim

private theorem square_bound {x A : ℤ} (lo : -A≤x) (hi : x≤A) : x^2≤A^2 := by
  nlinarith only [mul_nonneg (show 0≤A-x by omega) (show 0≤A+x by omega)]

private theorem only_sign {P D : ℤ} (pos : 0<P) (dv : P∣D)
    (lo : -(2*P)<D) (hi : D<2*P) (nz : D≠0) : D=P ∨ D= -P := by
  obtain ⟨k,rfl⟩ := dv
  have kl : -1≤k := by
    by_contra! bad
    have le := mul_le_mul_of_nonneg_left (show k≤ -2 by omega) pos.le
    linarith
  have kh : k≤1 := by
    by_contra! bad
    have le := mul_le_mul_of_nonneg_left (show 2≤k by omega) pos.le
    linarith
  interval_cases k <;> simp_all

theorem represent {p : ℕ} (hp : p.Prime) (hlarge : 11 < p)
    (h : ∃ r : ZMod p, r^2=3) :
    ∃ x y : ℤ, x^2-3*y^2=(p:ℤ) ∨ x^2-3*y^2= -(p:ℤ) := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨r,hr⟩ := h
  let A := Nat.sqrt (2*p-1)
  let B := Nat.sqrt ((2*p-1)/3)
  have ab : A^2<2*p := by
    have e := Nat.sqrt_le' (2*p-1)
    change A^2≤2*p-1 at e
    omega
  have bb : 3*B^2<2*p := by
    have e := Nat.sqrt_le' ((2*p-1)/3)
    change B^2≤(2*p-1)/3 at e
    omega
  have ah : 2*p≤(A+1)^2 := by
    have e := Nat.lt_succ_sqrt' (2*p-1)
    change 2*p-1<(A+1)^2 at e
    omega
  have bh : 2*p≤3*(B+1)^2 := by
    have e := Nat.lt_succ_sqrt' ((2*p-1)/3)
    change (2*p-1)/3<(B+1)^2 at e
    omega
  have card : p<(A+1)*(B+1) := by
    by_contra! bad
    have v := Nat.mul_le_mul ah bh
    have w := Nat.pow_le_pow_left bad 2
    nlinarith only [v,w,pow_pos hp.pos 2]
  let f : Fin (A+1) × Fin (B+1) → ZMod p := fun z => (z.1.val:ZMod p)-r*z.2.val
  obtain ⟨a,b,neq,hit⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa [ZMod.card] using card)
  let x : ℤ := (a.1.val:ℤ)-b.1.val
  let y : ℤ := (a.2.val:ℤ)-b.2.val
  have congr : (x:ZMod p)=r*(y:ZMod p) := by
    dsimp [f] at hit
    dsimp [x,y]
    push_cast
    linear_combination hit
  have zero : ((x^2-3*y^2:ℤ):ZMod p)=0 := by
    push_cast
    rw [congr,mul_pow,hr,sub_self]
  have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zero
  have nz : x^2-3*y^2≠0 := by
    intro eq
    obtain ⟨xz,yz⟩ := anisotropic eq
    apply neq
    dsimp [x,y] at xz yz
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have a1 := a.1.isLt
  have b1 := b.1.isLt
  have a2 := a.2.isLt
  have b2 := b.2.isLt
  have xs := square_bound (x:=x) (A:=(A:ℤ)) (by dsimp [x]; omega) (by dsimp [x]; omega)
  have ys := square_bound (x:=y) (A:=(B:ℤ)) (by dsimp [y]; omega) (by dsimp [y]; omega)
  have l1 : (A:ℤ)^2<2*(p:ℤ) := by exact_mod_cast ab
  have l2 : 3*(B:ℤ)^2<2*(p:ℤ) := by exact_mod_cast bb
  exact ⟨x,y,only_sign (by exact_mod_cast hp.pos) dv
    (by linarith only [sq_nonneg x,ys,l2]) (by linarith only [sq_nonneg y,xs,l1]) nz⟩

end Norm3

namespace CollisionPell

theorem descend (p : ℕ) (hp : 0 < p) (B Y : ℤ) (hB : 0 < B)
    (norm : 3*B^2-Y^2=2*(p:ℤ)^2) (prim : ¬ ((p:ℤ) ∣ B ∧ (p:ℤ) ∣ Y)) :
    ∃ b y : ℤ, 0 < b ∧ 0 ≤ y ∧ y < b ∧ b < p ∧
      3*b^2-y^2=2*(p:ℤ)^2 := by
  by_cases hlt : B < p
  · refine ⟨B,|Y|,hB,abs_nonneg _,?_,hlt,?_⟩
    · by_contra! hn
      have hq := mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ |Y|+B by positivity)
      have hs : (|Y|)^2=Y^2 := sq_abs _
      nlinarith [mul_pos (sub_pos.mpr hlt) (show 0<(p:ℤ)+B by positivity)]
    · simpa only [sq_abs] using norm
  by_cases he : B = p
  · subst B
    have hh : (Y-(p:ℤ))*(Y+p)=0 := by nlinarith
    rcases mul_eq_zero.mp hh with h | h
    · have : Y=p := by linarith
      exact (prim ⟨dvd_rfl,this ▸ dvd_rfl⟩).elim
    · have : Y=-(p:ℤ) := by linarith
      exact (prim ⟨dvd_rfl,this ▸ dvd_neg.mpr dvd_rfl⟩).elim
  have hbig : (p:ℤ)<B := by omega
  let a := |Y|
  have ha : 0 ≤ a := abs_nonneg _
  have ha2 : a^2=Y^2 := sq_abs _
  have hlo : B<a := by
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0≤B+a by linarith),
      mul_pos (sub_pos.mpr hbig) (show 0<B+(p:ℤ) by positivity)]
  have hhi : a<2*B := by
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0≤a+2*B by linarith),sq_pos_of_pos hB,
      sq_nonneg (p:ℤ)]
  have hnew : 0<2*B-a := by linarith
  have hpnew : ¬ ((p:ℤ) ∣ 2*B-a ∧ (p:ℤ) ∣ 2*a-3*B) := by
    rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    have hb' : (p:ℤ) ∣ B := ⟨2*u+v,by linarith⟩
    have ha' : (p:ℤ) ∣ a := ⟨3*u+2*v,by linarith⟩
    exact prim ⟨hb', (dvd_abs _ _).mp ha'⟩
  exact descend p hp (2*B-a) (2*a-3*B) hnew (by nlinarith) hpnew
termination_by B.toNat
decreasing_by omega

theorem small_pell {p : ℕ} (hp : p.Prime) (large : 11<p)
    (repr : ∃ x y : ℤ, x^2-3*y^2=(p:ℤ) ∨ x^2-3*y^2=-(p:ℤ)) :
    ∃ b y : ℤ, 0 < b ∧ 0 ≤ y ∧ y < b ∧ b < p ∧ 3*b^2-y^2=2*(p:ℤ)^2 := by
  obtain ⟨x,y,h⟩ := repr
  let B := x^2+3*y^2+2*x*y
  let Y := x^2+3*y^2+6*x*y
  have hprime : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (0:ℤ)<p := by exact_mod_cast hp.pos
  have nsq : (x^2-3*y^2)^2=(p:ℤ)^2 := by rcases h with h|h <;> rw [h] <;> ring
  have norm : 3*B^2-Y^2=2*(p:ℤ)^2 := by dsimp [B,Y]; linear_combination 2*nsq
  have hB : 0<B := by
    have hb : 0≤B := by dsimp [B]; nlinarith [sq_nonneg (x+y),sq_nonneg y]
    by_contra! hn
    have : B=0 := by omega
    rw [this] at norm
    nlinarith [sq_pos_of_pos hp0,sq_nonneg Y]
  have notboth : ¬ ((p:ℤ) ∣ x ∧ (p:ℤ) ∣ y) := by
    rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    rw [ha,hb] at h
    have bad : (p:ℤ) ∣ 1 := by
      rcases h with h|h
      · refine ⟨a^2-3*b^2,?_⟩
        apply mul_left_cancel₀ hp0.ne'
        nlinarith only [h]
      · refine ⟨-(a^2-3*b^2),?_⟩
        apply mul_left_cancel₀ hp0.ne'
        nlinarith only [h]
    exact hprime.not_dvd_one bad
  have p3 : ¬ (p:ℤ) ∣ 3 := by exact_mod_cast (Nat.not_dvd_of_pos_of_lt (by decide : 0<3) (by omega : 3<p))
  have p4 : ¬ (p:ℤ) ∣ 4 := by exact_mod_cast (Nat.not_dvd_of_pos_of_lt (by decide : 0<4) (by omega : 4<p))
  have hd : (p:ℤ) ∣ x^2-3*y^2 := by rcases h with h|h <;> simp [h]
  have prim : ¬ ((p:ℤ) ∣ B ∧ (p:ℤ) ∣ Y) := by
    rintro ⟨hb,hy⟩
    have eqdiff : Y-B=4*(x*y) := by dsimp [B,Y]; ring
    have prod : (p:ℤ) ∣ 4*(x*y) := eqdiff ▸ dvd_sub hy hb
    rcases hprime.dvd_or_dvd ((hprime.dvd_or_dvd prod).resolve_left p4) with hx|hy'
    · have hxx : (p:ℤ) ∣ x^2 := dvd_pow hx (by decide)
      have hyy : (p:ℤ) ∣ 3*y^2 := by simpa only [sub_sub_cancel] using dvd_sub hxx hd
      exact notboth ⟨hx,hprime.dvd_of_dvd_pow ((hprime.dvd_or_dvd hyy).resolve_left p3)⟩
    · have hyy : (p:ℤ) ∣ 3*y^2 := dvd_mul_of_dvd_right (dvd_pow hy' (by decide)) _
      have hxx : (p:ℤ) ∣ x^2 := by simpa only [sub_add_cancel] using dvd_add hd hyy
      exact notboth ⟨hprime.dvd_of_dvd_pow hxx,hy'⟩
  exact descend p hp.pos B Y hB norm prim

end CollisionPell

namespace CollisionWitness
open OMA.S_mo_315313

theorem coprime_inside {p n : ℕ} (hp : p.Prime) (hn : 0<n) (hlt : n<2*p)
    (hne : n≠p) : n.Coprime p := by
  apply (hp.coprime_iff_not_dvd.mpr ?_).symm
  rintro ⟨k,rfl⟩
  by_cases hk : k<2
  · interval_cases k <;> simp_all
  · have := Nat.mul_le_mul_left p (show 2≤k by omega)
    omega

theorem valid {p : ℕ} (hp : p.Prime) {u v : ℤ} (hu : 0<u) (huv : u<v)
    (h : u+v<p) : Admissible p (((p:ℤ)-u-v).toNat,((p:ℤ)+u).toNat,((p:ℤ)+v).toNat) := by
  unfold Admissible
  dsimp only
  refine ⟨by omega,by omega,by omega,by omega,?_,?_,?_,by omega⟩ <;>
    apply coprime_inside hp <;> omega

theorem value {p : ℕ} {x y a : ℤ} (hx : 0<x) (hy : 0<y) (hh : x+y<p)
    (ha : a<p)
    (eqn : 3*x*y*(x+y)=a*((p:ℤ)^2-x^2-x*y-y^2)) :
    f p (((p:ℤ)-x-y).toNat,((p:ℤ)+x).toNat,((p:ℤ)+y).toNat)=3/(3*(p:ℚ)-(a:ℚ)) := by
  have pn : 0<(p:ℤ) := by omega
  have A : 0<(p:ℤ)-x-y := by omega
  have B : 0<(p:ℤ)+x := by omega
  have C : 0<(p:ℤ)+y := by omega
  have Aq : ((((p:ℤ)-x-y).toNat : ℕ):ℚ)=(p:ℚ)-x-y := by
    exact_mod_cast Int.toNat_of_nonneg A.le
  have Bq : ((((p:ℤ)+x).toNat : ℕ):ℚ)=(p:ℚ)+x := by
    exact_mod_cast Int.toNat_of_nonneg B.le
  have Cq : ((((p:ℤ)+y).toNat : ℕ):ℚ)=(p:ℚ)+y := by
    exact_mod_cast Int.toNat_of_nonneg C.le
  have Apos : 0<(p:ℚ)-x-y := by exact_mod_cast A
  have Bpos : 0<(p:ℚ)+x := by exact_mod_cast B
  have Cpos : 0<(p:ℚ)+y := by exact_mod_cast C
  have Jpos : 0<3*(p:ℚ)-a := by exact_mod_cast (show 0<3*(p:ℤ)-a by omega)
  have e : 3*(x:ℚ)*y*(x+y)=(a:ℚ)*((p:ℚ)^2-x^2-x*y-y^2) := by exact_mod_cast eqn
  unfold f; simp only [Aq,Bq,Cq]
  apply (div_eq_div_iff (mul_pos (mul_pos Apos Bpos) Cpos).ne' Jpos.ne').2
  linear_combination e

theorem pell_odd {p : ℕ} (hp : p.Prime) (large : 11<p) {b y : ℤ}
    (norm : 3*b^2-y^2=2*(p:ℤ)^2) : b%2=1 ∧ y%2=1 := by
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  have h4 : 3*(b:ZMod 4)^2-(y:ZMod 4)^2=2*(p:ZMod 4)^2 := by
    have e := congrArg (fun z : ℤ => (z : ZMod 4)) norm
    simpa using e
  rw [hk] at h4
  push_cast at h4
  have table : ∀ (u v k : ZMod 4), 3*u^2-v^2=2*(2*k+1)^2 →
      (u=1 ∨ u=3) ∧ (v=1 ∨ v=3) := by decide
  obtain ⟨hb,hy⟩ := table _ _ _ h4
  have odd_of (a : ℤ) (h : (a : ZMod 4)=1 ∨ (a:ZMod 4)=3) : a%2=1 := by
    rcases h with h|h
    · have := (ZMod.intCast_eq_intCast_iff' a 1 4).mp h; omega
    · have := (ZMod.intCast_eq_intCast_iff' a 3 4).mp h; omega
  exact ⟨odd_of _ hb,odd_of _ hy⟩

theorem of_pell {p : ℕ} (hp : p.Prime) (large : 11<p)
    (cert : ∃ b y : ℤ, 0<b ∧ 0≤y ∧ y<b ∧ b<p ∧ 3*b^2-y^2=2*(p:ℤ)^2) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  obtain ⟨b,y,hb,hy,hyb,hbp,norm⟩ := cert
  obtain ⟨bo,yo⟩ := pell_odd hp large norm
  have po : p%2=1 := (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega)))
  let x := (b-y)/2
  let v := (b+y)/2
  let d := ((p:ℤ)-b)/2
  have ex : 2*x=b-y := by dsimp [x]; omega
  have ev : 2*v=b+y := by dsimp [v]; omega
  have ed : 2*d=(p:ℤ)-b := by dsimp [d]; omega
  have dx : 0<d := by omega
  have db : d<b := by
    by_contra! hn
    have hpb : 3*b≤(p:ℤ) := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr hpb) (show 0≤(p:ℤ)+3*b by linarith),
      sq_pos_of_pos hb,sq_nonneg y]
  have v0 : 0<x := by omega
  have xv : x<v := by omega
  refine ⟨_,_,valid hp v0 xv (by omega),valid hp dx db (by omega),?_,?_⟩
  · intro eqs
    have := congrArg Prod.fst eqs
    change ((p:ℤ)-x-v).toNat=((p:ℤ)-d-b).toNat at this
    omega
  · rw [value v0 (by omega : 0<v) (by omega) hbp,
      value dx hb (by omega) hbp]
    · have : (p:ℤ)=2*d+b := by omega
      rw [this]; ring
    · have s : v=b-x := by omega
      have t : y=b-2*x := by omega
      rw [s]; rw [t] at norm
      have h : b^2+2*x*(b-x)-(p:ℤ)^2=0 := by nlinarith only [norm]
      linear_combination b*h

end CollisionWitness

namespace OMA.R_mo_315313_R1

open OMA.S_mo_315313

/-- Nonsplit primes which are 1 modulo 4. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 11 < p → p%12=5 →
  ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t

/-- Nonsplit primes which are 1 modulo 3. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 11 < p → p%12=7 →
  ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t

theorem main : H1 → H2 → type_of% @OMA.S_mo_315313.main := by
  intro five seven p hp large
  by_cases split : p%12=1 ∨ p%12=11
  · exact CollisionWitness.of_pell hp large (CollisionPell.small_pell hp large
      (Norm3.represent hp large (TripleCollisions.exists_sq_three hp large split)))
  · by_cases hf : p%12=5
    · exact five p hp large hf
    apply seven p hp large
    have odd : p%2=1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have three : ¬ 3 ∣ p := fun h => by rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
    omega

end OMA.R_mo_315313_R1
