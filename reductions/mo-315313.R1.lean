import OMAStatements.S_mo_315313

/-!
# Collisions in the split prime classes and a further norm criterion

Original question by Sudharsan Rajendiran, MathOverflow 315313. For every prime
p > 11 splitting in Q(√2) or Q(√3), construct two distinct admissible triples
with equal values. A second sufficient condition is a bounded solution of
3 B² − 2 Y² = p² with 3 dividing B. Only the classes 5 and 19 modulo 24
without this certificate are needed in H1 and H2.

For the √2 construction use 2 B² − Y² = p² and reduce to 0 ≤ Y < B < p.
The congruences modulo 6 choose between three pairs of explicit triples.
On the resulting conic, the bounds on their coordinates follow from positive
quadratics on a rational interval. The only exceptional primes are 7 and 23.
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

/-! A rectangle of residues gives a short nonzero multiple of p in the real quadratic norm. -/
namespace Norm2

private theorem anisotropic {x y : ℤ} (eq : x^2-2*y^2=0) : x=0 ∧ y=0 := by
  by_cases zero : y=0
  · subst y
    simp at eq
    exact ⟨eq,rfl⟩
  · have val : x^2=2*y^2 := by omega
    have rat : (x:ℚ)^2=2*(y:ℚ)^2 := by exact_mod_cast val
    have yn : (y:ℚ)≠0 := by exact_mod_cast zero
    have root : ((x:ℚ)/(y:ℚ))^2=2 := by
      rw [div_pow]
      exact (div_eq_iff (pow_ne_zero _ yn)).mpr rat
    have no : ¬IsSquare (2:ℚ) := by norm_num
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
    (h : ∃ r : ZMod p, r^2=2) :
    ∃ x y : ℤ, x^2-2*y^2=(p:ℤ) ∨ x^2-2*y^2= -(p:ℤ) := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨r,hr⟩ := h
  let A := Nat.sqrt (2*p-1)
  let B := Nat.sqrt ((2*p-1)/2)
  have ab : A^2<2*p := by
    have e := Nat.sqrt_le' (2*p-1)
    change A^2≤2*p-1 at e
    omega
  have bb : 2*B^2<2*p := by
    have e := Nat.sqrt_le' ((2*p-1)/2)
    change B^2≤(2*p-1)/2 at e
    omega
  have ah : 2*p≤(A+1)^2 := by
    have e := Nat.lt_succ_sqrt' (2*p-1)
    change 2*p-1<(A+1)^2 at e
    omega
  have bh : 2*p≤2*(B+1)^2 := by
    have e := Nat.lt_succ_sqrt' ((2*p-1)/2)
    change (2*p-1)/2<(B+1)^2 at e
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
  have zero : ((x^2-2*y^2:ℤ):ZMod p)=0 := by
    push_cast
    rw [congr,mul_pow,hr,sub_self]
  have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zero
  have nz : x^2-2*y^2≠0 := by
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
  have l2 : 2*(B:ℤ)^2<2*(p:ℤ) := by exact_mod_cast bb
  exact ⟨x,y,only_sign (by exact_mod_cast hp.pos) dv
    (by linarith only [sq_nonneg x,ys,l2]) (by linarith only [sq_nonneg y,xs,l1]) nz⟩

end Norm2

namespace CollisionPellTwo

theorem descend (p : ℕ) (hp : 0 < p) (B Y : ℤ) (hB : 0 < B)
    (norm : 2*B^2-Y^2=(p:ℤ)^2) (prim : ¬ ((p:ℤ) ∣ B ∧ (p:ℤ) ∣ Y)) :
    ∃ b y : ℤ, 0 < b ∧ 0 ≤ y ∧ y < b ∧ b < p ∧
      2*b^2-y^2=(p:ℤ)^2 := by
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
  have hhi : 2*a<3*B := by
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0≤2*a+3*B by linarith),sq_pos_of_pos hB,
      sq_nonneg (p:ℤ)]
  have hnew : 0<3*B-2*a := by linarith
  have hpnew : ¬ ((p:ℤ) ∣ 3*B-2*a ∧ (p:ℤ) ∣ 3*a-4*B) := by
    rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    have hb' : (p:ℤ) ∣ B := ⟨3*u+2*v,by linarith⟩
    have ha' : (p:ℤ) ∣ a := ⟨4*u+3*v,by linarith⟩
    exact prim ⟨hb', (dvd_abs _ _).mp ha'⟩
  exact descend p hp (3*B-2*a) (3*a-4*B) hnew (by nlinarith) hpnew
termination_by B.toNat
decreasing_by omega

theorem small_pell {p : ℕ} (hp : p.Prime) (large : 11<p)
    (repr : ∃ x y : ℤ, x^2-2*y^2=(p:ℤ) ∨ x^2-2*y^2=-(p:ℤ)) :
    ∃ b y : ℤ, 0 < b ∧ 0 ≤ y ∧ y < b ∧ b < p ∧ 2*b^2-y^2=(p:ℤ)^2 := by
  obtain ⟨x,y,h⟩ := repr
  let B := x^2+2*y^2+2*x*y
  let Y := x^2+2*y^2+4*x*y
  have hprime : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (0:ℤ)<p := by exact_mod_cast hp.pos
  have nsq : (x^2-2*y^2)^2=(p:ℤ)^2 := by rcases h with h|h <;> rw [h] <;> ring
  have norm : 2*B^2-Y^2=(p:ℤ)^2 := by dsimp [B,Y]; linear_combination nsq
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
      · refine ⟨a^2-2*b^2,?_⟩
        apply mul_left_cancel₀ hp0.ne'
        nlinarith only [h]
      · refine ⟨-(a^2-2*b^2),?_⟩
        apply mul_left_cancel₀ hp0.ne'
        nlinarith only [h]
    exact hprime.not_dvd_one bad
  have p2 : ¬ (p:ℤ) ∣ 2 := by exact_mod_cast (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p))
  have hd : (p:ℤ) ∣ x^2-2*y^2 := by rcases h with h|h <;> simp [h]
  have prim : ¬ ((p:ℤ) ∣ B ∧ (p:ℤ) ∣ Y) := by
    rintro ⟨hb,hy⟩
    have eqdiff : Y-B=2*(x*y) := by dsimp [B,Y]; ring
    have prod : (p:ℤ) ∣ 2*(x*y) := eqdiff ▸ dvd_sub hy hb
    rcases hprime.dvd_or_dvd ((hprime.dvd_or_dvd prod).resolve_left p2) with hx|hy'
    · have hxx : (p:ℤ) ∣ x^2 := dvd_pow hx (by decide)
      have hyy : (p:ℤ) ∣ 2*y^2 := by simpa only [sub_sub_cancel] using dvd_sub hxx hd
      exact notboth ⟨hx,hprime.dvd_of_dvd_pow ((hprime.dvd_or_dvd hyy).resolve_left p2)⟩
    · have hyy : (p:ℤ) ∣ 2*y^2 := dvd_mul_of_dvd_right (dvd_pow hy' (by decide)) _
      have hxx : (p:ℤ) ∣ x^2 := by simpa only [sub_add_cancel] using dvd_add hd hyy
      exact notboth ⟨hprime.dvd_of_dvd_pow hxx,hy'⟩
  exact descend p hp.pos B Y hB norm prim

end CollisionPellTwo

/-! The three integral rows of the square-root-of-two collision construction. -/

namespace TripleCollisions

theorem exists_sq_two {p : ℕ} (hp : p.Prime) (h : 11 < p)
    (hr : p % 8 = 1 ∨ p % 8 = 7) : ∃ r : ZMod p, r^2 = 2 := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).2 hr
  exact ⟨r,by simpa [pow_two] using hr.symm⟩

private theorem norm_residues : ∀ P B Y : ZMod 12,
    (P.val%6=1 ∨ P.val%6=5) → 2*B^2-Y^2=P^2 →
    (B.val%6=1 ∨ B.val%6=5) ∧ (Y.val%6=1 ∨ Y.val%6=5) := by decide +kernel

theorem split_two_residue_rows {p : ℕ} (hp : p.Prime) (h : 11<p) (B Y : ℤ)
    (norm : 2*B^2-Y^2=(p:ℤ)^2) :
    (B%3=(p:ℤ)%3 ∧ Y%3=(p:ℤ)%3 ∧
      (6:ℤ)∣(-3*(p:ℤ)+6*B+3*Y) ∧ 6∣(3*(p:ℤ)-3*B-6*Y) ∧
      6∣(-2*(p:ℤ)+3*B-Y) ∧ 6∣(5*(p:ℤ)-2*B+3*Y)) ∨
    (B%3=(p:ℤ)%3 ∧ Y%3=(-(p:ℤ))%3 ∧
      (6:ℤ)∣(-3*(p:ℤ)+6*B-3*Y) ∧ 6∣(3*(p:ℤ)-3*B+6*Y) ∧
      6∣(-2*(p:ℤ)+3*B+Y) ∧ 6∣(5*(p:ℤ)-2*B-3*Y)) ∨
    (B%3=(-(p:ℤ))%3 ∧ (Y%3=(p:ℤ)%3 ∨ Y%3=(-(p:ℤ))%3) ∧
      (6:ℤ)∣(-3*(p:ℤ)+6*B-3*Y) ∧ 6∣(-3*(p:ℤ)+6*B+3*Y) ∧
      6∣(-2*(p:ℤ)+4*B) ∧ 6∣(6*(p:ℤ)-6*B)) := by
  have two : ¬2∣p := fun d => (by omega : p≠2) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp d).symm
  have three : ¬3∣p := fun d => (by omega : p≠3) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp d).symm
  have p6 : p%6=1 ∨ p%6=5 := by omega
  have norm12 : 2*(B:ZMod 12)^2-(Y:ZMod 12)^2=(p:ZMod 12)^2 := by
    simpa using congrArg (Int.castRingHom (ZMod 12)) norm
  have ⟨b12,y12⟩ := norm_residues (p:ZMod 12) (B:ZMod 12) (Y:ZMod 12) (by rw [ZMod.val_natCast]; omega) norm12
  have bv := ZMod.val_intCast (n:=12) B
  have yv := ZMod.val_intCast (n:=12) Y
  have b6 : B%6=1 ∨ B%6=5 := by omega
  have y6 : Y%6=1 ∨ Y%6=5 := by omega
  have p6int : (p:ℤ)%6=1 ∨ (p:ℤ)%6=5 := by exact_mod_cast p6
  clear bv yv b12 y12 p6 norm12 two three norm hp h
  by_cases sameB : B%3=(p:ℤ)%3
  · by_cases sameY : Y%3=(p:ℤ)%3
    · left; exact ⟨sameB,sameY,by omega,by omega,by omega,by omega⟩
    · right; left; exact ⟨sameB,by omega,by omega,by omega,by omega,by omega⟩
  · right; right; exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩

end TripleCollisions

namespace CollisionTwoSections

theorem parameters {P B Y : ℚ} (hY : 0 ≤ Y) (hB : Y < B) (hP : B < P)
    (hn : 2*B^2-Y^2=P^2) : ∃ k t : ℚ, 0<k ∧ 0<t ∧ t<293/1000 ∧
    P=k*(1-2*t^2) ∧ B=k*(1-2*t+2*t^2) ∧ Y=k*(1-4*t+2*t^2) := by
  let L := P+2*B-Y
  let t := (B-Y)/L
  have hL : 0<L := by dsimp [L]; linarith
  have ht : 0<t := div_pos (sub_pos.mpr hB) hL
  have he : t*L=B-Y := (div_mul_cancel₀ _ hL.ne')
  have half : t<1/2 := by
    apply (div_lt_iff₀ hL).2
    dsimp [L]; linarith
  have eqP : P=L/2*(1-2*t^2) := by
    apply mul_right_cancel₀ hL.ne'
    have h : (t*L)^2=(B-Y)^2 := congrArg (fun z : ℚ => z^2) he
    dsimp [L] at h ⊢
    nlinarith only [h,hn]
  have eqB : B=L/2*(1-2*t+2*t^2) := by
    dsimp [L] at he eqP ⊢
    nlinarith only [he,eqP]
  have eqY : Y=L/2*(1-4*t+2*t^2) := by
    dsimp [L] at he eqB ⊢
    nlinarith only [he,eqB]
  refine ⟨L/2,t,by linarith,ht,?_,eqP,eqB,eqY⟩
  have hy' : 0≤1-4*t+2*t^2 := nonneg_of_mul_nonneg_right (eqY ▸ hY) (by linarith : 0<L/2)
  by_contra! bad
  have le := mul_nonneg (sub_nonneg.mpr bad) (show 0≤4-2*(t+293/1000) by linarith)
  nlinarith only [hy',le]

end CollisionTwoSections

namespace CollisionTwoSections

theorem exceptional {p : ℕ} (hp : p.Prime) (large : 11<p) (not23 : p≠23)
    {B Y : ℤ} {k t : ℚ} (pEq : (p:ℚ)=k*(1-2*t^2))
    (bEq : (B:ℚ)=k*(1-2*t+2*t^2)) (yEq : (Y:ℚ)=k*(1-4*t+2*t^2)) :
    t≠1/4 ∧ t≠1/5 := by
  constructor
  · intro et
    rw [et] at pEq yEq
    norm_num at pEq yEq
    have e : (p:ℚ)=7*Y := by linarith only [pEq,yEq]
    have ei : (p:ℤ)=7*Y := by exact_mod_cast e
    have h : (7:ℤ)∣(p:ℤ) := ⟨Y,ei⟩
    have hn : 7∣p := by exact_mod_cast h
    rcases (Nat.dvd_prime hp).mp hn with h|h <;> omega
  · intro et
    rw [et] at pEq bEq yEq
    norm_num at pEq bEq yEq
    have e : (p:ℚ)=23*(5*Y-2*B) := by linarith only [pEq,bEq,yEq]
    have ei : (p:ℤ)=23*(5*Y-2*B) := by exact_mod_cast e
    have h : (23:ℤ)∣(p:ℤ) := ⟨5*Y-2*B,ei⟩
    have hn : 23∣p := by exact_mod_cast h
    rcases (Nat.dvd_prime hp).mp hn with h|h <;> omega

end CollisionTwoSections

namespace Sorted2
open OMA.S_mo_315313

private theorem coord {p : ℕ} (hp : p.Prime) {a : ℚ}
    (ia : ∃ u : ℤ, (u : ℚ)=a) (nz : a≠0) (bd : |a|<(p : ℚ)) :
    ∃ n : ℕ, (n : ℚ)=(p : ℚ)+a ∧ 0<n ∧ n<2*p ∧ n.Coprime p := by
  obtain ⟨z, rfl⟩ := ia
  have lo : -(p : ℤ)<z := by exact_mod_cast (abs_lt.mp bd).1
  have hi : z<(p : ℤ) := by exact_mod_cast (abs_lt.mp bd).2
  have nonzero : z≠0 := by exact_mod_cast nz
  let n := ((p : ℤ)+z).toNat
  have pos : 0<n := by dsimp [n]; omega
  have upper : n<2*p := by dsimp [n]; omega
  have notp : n≠p := by dsimp [n]; omega
  refine ⟨n, ?_, pos, upper, (hp.coprime_iff_not_dvd.mpr ?_).symm⟩
  · exact_mod_cast Int.toNat_of_nonneg (show 0≤(p : ℤ)+z by omega)
  · rintro ⟨k, hk⟩
    by_cases small : k<2
    · interval_cases k <;> simp_all
    · have lb := Nat.mul_le_mul_left p (show 2≤k by omega)
      omega

private theorem ordered {p : ℕ} {a b c : ℚ} {x y z : ℕ}
    (ex : (x : ℚ)=(p : ℚ)+a) (ey : (y : ℚ)=(p : ℚ)+b) (ez : (z : ℚ)=(p : ℚ)+c)
    (hx : 0<x) (hz : z<2*p) (cx : x.Coprime p) (cy : y.Coprime p) (cz : z.Coprime p)
    (hab : a<b) (hbc : b<c) (hs : a+b+c=0) :
    Admissible p (x,y,z) ∧ ({(x : ℚ)-p, (y : ℚ)-p, (z : ℚ)-p} : Finset ℚ)=({a,b,c} : Finset ℚ) ∧
      f p (x,y,z)=(((p : ℚ)^2+a*b+a*c+b*c) / ((p+a)*(p+b)*(p+c))) := by
  have xy : (x : ℚ)<y := by linarith
  have yz : (y : ℚ)<z := by linarith
  have add : (x : ℚ)+y+z=3*(p : ℚ) := by linarith
  refine ⟨⟨hx, by exact_mod_cast xy, by exact_mod_cast yz, hz, cx, cy, cz,
    by exact_mod_cast add⟩, ?_, ?_⟩
  · simp [ex, ey, ez]
  · simp only [f, ex, ey, ez]
    congr 1
    linear_combination 2*(p : ℚ)*hs

theorem realize_explicit {p : ℕ} (hp : p.Prime) {a b c : ℚ}
    (ia : ∃ u : ℤ, (u : ℚ)=a) (ib : ∃ u : ℤ, (u : ℚ)=b) (ic : ∃ u : ℤ, (u : ℚ)=c)
    (hs : a+b+c=0) (hd : a≠b ∧ a≠c ∧ b≠c) (hn : a≠0 ∧ b≠0 ∧ c≠0)
    (hb : |a|<(p : ℚ) ∧ |b|<(p : ℚ) ∧ |c|<(p : ℚ)) :
    ∃ t : ℕ × ℕ × ℕ, Admissible p t ∧ ({(t.1 : ℚ)-p, (t.2.1 : ℚ)-p, (t.2.2 : ℚ)-p} : Finset ℚ)=({a,b,c} : Finset ℚ) ∧
      f p t=(((p : ℚ)^2+a*b+a*c+b*c) / ((p+a)*(p+b)*(p+c))) := by
  obtain ⟨x,ex,px,ux,cx⟩ := coord hp ia hn.1 hb.1
  obtain ⟨y,ey,py,uy,cy⟩ := coord hp ib hn.2.1 hb.2.1
  obtain ⟨z,ez,pz,uz,cz⟩ := coord hp ic hn.2.2 hb.2.2
  have close {t : ℕ × ℕ × ℕ} {u v w : ℚ}
      (h : Admissible p t ∧ ({(t.1 : ℚ)-p, (t.2.1 : ℚ)-p, (t.2.2 : ℚ)-p} : Finset ℚ)=({u,v,w}:Finset ℚ) ∧ f p t=(((p : ℚ)^2+u*v+u*w+v*w) / ((p+u)*(p+v)*(p+w))))
      (he : ({u,v,w}:Finset ℚ)={a,b,c}) (hv : (((p : ℚ)^2+u*v+u*w+v*w) / ((p+u)*(p+v)*(p+w)))=(((p : ℚ)^2+a*b+a*c+b*c) / ((p+a)*(p+b)*(p+c)))) :
      ∃ t : ℕ × ℕ × ℕ, Admissible p t ∧ ({(t.1 : ℚ)-p, (t.2.1 : ℚ)-p, (t.2.2 : ℚ)-p} : Finset ℚ)=({a,b,c} : Finset ℚ) ∧
        f p t=(((p : ℚ)^2+a*b+a*c+b*c) / ((p+a)*(p+b)*(p+c))) := ⟨t,h.1,h.2.1.trans he,h.2.2.trans hv⟩
  rcases lt_or_gt_of_ne hd.1 with ab|ba
  · rcases lt_or_gt_of_ne hd.2.2 with bc|cb
    · exact ⟨_,ordered ex ey ez px uz cx cy cz ab bc hs⟩
    · rcases lt_or_gt_of_ne hd.2.1 with ac|ca
      · apply close (ordered ex ez ey px uy cx cz cy ac cb (by linarith))
        all_goals first | (ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
                        | (congr 1 <;> ring)
      · apply close (ordered ez ex ey pz uy cz cx cy ca ab (by linarith))
        all_goals first | (ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
                        | (congr 1 <;> ring)
  · rcases lt_or_gt_of_ne hd.2.1 with ac|ca
    · apply close (ordered ey ex ez py uz cy cx cz ba ac (by linarith))
      all_goals first | (ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
                      | (congr 1 <;> ring)
    · rcases lt_or_gt_of_ne hd.2.2 with bc|cb
      · apply close (ordered ey ez ex py ux cy cz cx bc ca (by linarith))
        all_goals first | (ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
                        | (congr 1 <;> ring)
      · apply close (ordered ez ey ex pz ux cz cy cx cb ba (by linarith))
        all_goals first | (ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
                        | (congr 1 <;> ring)

end Sorted2

namespace CollisionTwoSections

theorem symmetric_value {P a b c u v w : ℚ}
    (hs : a+b+c=0) (ht : u+v+w=0)
    (bounds : |a|<P ∧ |b|<P ∧ |c|<P ∧ |u|<P ∧ |v|<P ∧ |w|<P)
    (id : a*b*c*(P^2+u*v+v*w+u*w)=u*v*w*(P^2+a*b+b*c+a*c)) :
    (P^2+a*b+a*c+b*c)/((P+a)*(P+b)*(P+c)) =
    (P^2+u*v+u*w+v*w)/((P+u)*(P+v)*(P+w)) := by
  obtain ⟨ha,hb,hc,hu,hv,hw⟩ := bounds
  have pos (x : ℚ) (h : |x|<P) : 0<P+x := by linarith [(abs_lt.mp h).1]
  apply (div_eq_div_iff (mul_pos (mul_pos (pos _ ha) (pos _ hb)) (pos _ hc)).ne'
    (mul_pos (mul_pos (pos _ hu) (pos _ hv)) (pos _ hw)).ne').2
  have ec : c= -a-b := by linarith only [hs]
  have ew : w= -u-v := by linarith only [ht]
  rw [ec,ew] at id ⊢
  linear_combination -id

end CollisionTwoSections

namespace CollisionTwoSections
open OMA.S_mo_315313

theorem make_row {p : ℕ} (hp : p.Prime) {a b c u v w : ℚ}
    (ib : ∃ z : ℤ, (z:ℚ)=b) (ic : ∃ z : ℤ, (z:ℚ)=c)
    (iv : ∃ z : ℤ, (z:ℚ)=v) (iw : ∃ z : ℤ, (z:ℚ)=w)
    (hs : a+b+c=0) (ht : u+v+w=0)
    (data : (|a|<(p:ℚ) ∧ |b|<(p:ℚ) ∧ |c|<(p:ℚ) ∧ |u|<(p:ℚ) ∧ |v|<(p:ℚ) ∧ |w|<(p:ℚ)) ∧
      (a≠0 ∧ b≠0 ∧ c≠0 ∧ u≠0 ∧ v≠0 ∧ w≠0) ∧
      (a≠b ∧ a≠c ∧ b≠c ∧ u≠v ∧ u≠w ∧ v≠w) ∧ (a≠u ∧ a≠v ∧ a≠w) ∧
      a*b*c*((p:ℚ)^2+u*v+v*w+u*w) = u*v*w*((p:ℚ)^2+a*b+b*c+a*c)) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  have complete {a b c : ℚ} (ib : ∃ z : ℤ, (z:ℚ)=b) (ic : ∃ z : ℤ, (z:ℚ)=c)
      (h : a+b+c=0) : ∃ z : ℤ, (z:ℚ)=a := by
    obtain ⟨z,rfl⟩ := ib
    obtain ⟨w,rfl⟩ := ic
    exact ⟨-z-w,by push_cast; linarith only [h]⟩
  obtain ⟨bounds,⟨an,bn,cn,un,vn,wn⟩,⟨ab,ac,bc,uv,uw,vw⟩,⟨au,av,aw⟩,id⟩ := data
  have val := symmetric_value hs ht bounds id
  obtain ⟨ba,bb,cb,bu,bv,bw⟩ := bounds
  obtain ⟨s,sv,sc,sf⟩ := Sorted2.realize_explicit hp (complete ib ic hs) ib ic hs ⟨ab,ac,bc⟩ ⟨an,bn,cn⟩ ⟨ba,bb,cb⟩
  obtain ⟨t,tv,tc,tf⟩ := Sorted2.realize_explicit hp (complete iv iw ht) iv iw ht ⟨uv,uw,vw⟩ ⟨un,vn,wn⟩ ⟨bu,bv,bw⟩
  refine ⟨s,t,sv,tv,?_,sf.trans (val.trans tf.symm)⟩
  intro same
  subst t
  have mem : a ∈ ({u,v,w} : Finset ℚ) := (sc.symm.trans tc) ▸ (by simp : a ∈ ({a,b,c} : Finset ℚ))
  simpa [au,av,aw] using mem

end CollisionTwoSections

namespace CollisionTwoSections

private theorem positive_bernstein {a b c t r : ℚ} (hr : 0<r) (ht : 0<t) (hlt : t<r)
    (h0 : 0≤a) (h1 : 0≤2*a+b*r) (h2 : 0≤a+b*r+c*r^2)
    (npos : 0<a ∨ 0<2*a+b*r ∨ 0<a+b*r+c*r^2) : 0<a+b*t+c*t^2 := by
  have l : 0<r-t := by linarith
  have A := mul_nonneg h0 (sq_nonneg (r-t))
  have B := mul_nonneg h1 (mul_pos ht l).le
  have C := mul_nonneg h2 (sq_nonneg t)
  have id : r^2*(a+b*t+c*t^2) = a*(r-t)^2 + (2*a+b*r)*(t*(r-t)) + (a+b*r+c*r^2)*t^2 := by ring
  have pos : 0<r^2*(a+b*t+c*t^2) := by
    rw [id]
    rcases npos with h|h|h
    · linarith [mul_pos h (sq_pos_of_pos l)]
    · linarith [mul_pos h (mul_pos ht l)]
    · linarith [mul_pos h (sq_pos_of_pos ht)]
  exact pos_of_mul_pos_right pos (sq_nonneg r)

theorem bound_1 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(0 + (8)*t + (-4)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_2 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(0 + (10)*t + (-12)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_3 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(0 + (18)*t + (-24)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_4 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(0 + (18)*t + (-12)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_5 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(0 + (24)*t + (-48)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_6 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(0 + (24)*t + (-36)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_7 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(0 + (30)*t + (-36)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_8 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(4 + (-6)*t + (-4)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_9 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(4 + (-4)*t + (0)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_10 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(4 + (8)*t + (-24)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_11 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(4 + (10)*t + (-24)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_12 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(6 + (-16)*t + (8)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_13 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(6 + (-12)*t + (12)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_14 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(6 + (-6)*t + (-12)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_15 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(6 + (-2)*t + (-4)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_16 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(6 + (0)*t + (-24)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_17 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(6 + (0)*t + (0)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_18 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(6 + (2)*t + (-20)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_19 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(6 + (6)*t + (-12)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_20 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(6 + (12)*t + (-36)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_21 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(6 + (16)*t + (-32)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_22 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(8 + (-10)*t + (0)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_23 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(8 + (-8)*t + (0)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_24 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(8 + (4)*t + (-24)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_25 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(8 + (6)*t + (-20)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_26 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(12 + (-30)*t + (12)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_27 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(12 + (-24)*t + (12)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_28 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(12 + (-24)*t + (24)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_29 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(12 + (-18)*t + (-12)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_30 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(12 + (-18)*t + (0)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_31 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(12 + (-10)*t + (-12)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

theorem bound_32 (t : ℚ) (ht : 0<t) (hr : t<293/1000) : 0<(12 + (-8)*t + (-20)*t^2) := by
  apply positive_bernstein (r := 293/1000) (by norm_num) ht hr <;> norm_num

end CollisionTwoSections

namespace CollisionTwoSections

private theorem no_quadratic {a b c t : ℚ} (h : ¬IsSquare (b^2-4*a*c)) : a+b*t+c*t^2≠0 := by
  intro e
  apply h
  refine ⟨b+2*c*t,?_⟩
  linear_combination (-4*c)*e

theorem nonzero_1 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-12 + (18)*t + (8)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_2 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-12 + (36)*t + (-12)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_3 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-12 + (48)*t + (-60)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_4 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-8 + (28)*t + (-24)*t^2)≠0 := by
  intro h
  have e : ((-48)*t+(28)-(4))*((-48)*t+(28)+(4))=0 := by
    linear_combination (-96)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_5 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-8 + (32)*t + (-48)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_6 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-6 + (2)*t + (8)*t^2)≠0 := by
  intro h
  have e : ((16)*t+(2)-(14))*((16)*t+(2)+(14))=0 := by
    linear_combination (32)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_7 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-6 + (6)*t + (16)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_8 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-6 + (10)*t + (0)*t^2)≠0 := by
  intro h
  first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_9 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-6 + (12)*t + (-12)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_10 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-6 + (12)*t + (-8)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_11 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-6 + (18)*t + (-24)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_12 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-6 + (18)*t + (-12)*t^2)≠0 := by
  intro h
  have e : ((-24)*t+(18)-(6))*((-24)*t+(18)+(6))=0 := by
    linear_combination (-48)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_13 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-6 + (18)*t + (12)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_14 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-6 + (24)*t + (-48)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_15 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-6 + (24)*t + (-36)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_16 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-6 + (24)*t + (-12)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_17 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-6 + (30)*t + (-24)*t^2)≠0 := by
  intro h
  have e : ((-48)*t+(30)-(18))*((-48)*t+(30)+(18))=0 := by
    linear_combination (-96)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_18 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-4 + (4)*t + (-4)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_19 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-4 + (4)*t + (0)*t^2)≠0 := by
  intro h
  first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_20 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-4 + (24)*t + (-20)*t^2)≠0 := by
  intro h
  have e : ((-40)*t+(24)-(16))*((-40)*t+(24)+(16))=0 := by
    linear_combination (-80)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_21 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-4 + (28)*t + (-48)*t^2)≠0 := by
  intro h
  have e : ((-96)*t+(28)-(4))*((-96)*t+(28)+(4))=0 := by
    linear_combination (-192)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_22 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-2 + (-22)*t + (28)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_23 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-2 + (-16)*t + (36)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_24 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-2 + (-6)*t + (8)*t^2)≠0 := by
  intro h
  have e : ((16)*t+(-6)-(10))*((16)*t+(-6)+(10))=0 := by
    linear_combination (32)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_25 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (-2 + (-4)*t + (12)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_26 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (0 + (-6)*t + (0)*t^2)≠0 := by
  intro h
  first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_27 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (0 + (-4)*t + (-8)*t^2)≠0 := by
  intro h
  have e : ((-16)*t+(-4)-(4))*((-16)*t+(-4)+(4))=0 := by
    linear_combination (-32)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_28 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (0 + (-2)*t + (8)*t^2)≠0 := by
  intro h
  have e : ((16)*t+(-2)-(2))*((16)*t+(-2)+(2))=0 := by
    linear_combination (32)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_29 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (0 + (0)*t + (12)*t^2)≠0 := by
  intro h
  have e : ((24)*t+(0)-(0))*((24)*t+(0)+(0))=0 := by
    linear_combination (48)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_30 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (0 + (12)*t + (-24)*t^2)≠0 := by
  intro h
  have e : ((-48)*t+(12)-(12))*((-48)*t+(12)+(12))=0 := by
    linear_combination (-96)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_31 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (0 + (16)*t + (-20)*t^2)≠0 := by
  intro h
  have e : ((-40)*t+(16)-(16))*((-40)*t+(16)+(16))=0 := by
    linear_combination (-80)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_32 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (2 + (-26)*t + (32)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_33 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (2 + (-20)*t + (36)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_34 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (2 + (-10)*t + (12)*t^2)≠0 := by
  intro h
  have e : ((24)*t+(-10)-(2))*((24)*t+(-10)+(2))=0 := by
    linear_combination (48)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_35 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (2 + (-8)*t + (12)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_36 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (6 + (-36)*t + (24)*t^2)≠0 := by
  apply no_quadratic
  norm_num

theorem nonzero_37 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (6 + (-24)*t + (24)*t^2)≠0 := by
  intro h
  have e : ((48)*t+(-24)-(0))*((48)*t+(-24)+(0))=0 := by
    linear_combination (96)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_38 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (6 + (-18)*t + (0)*t^2)≠0 := by
  intro h
  first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_39 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (6 + (-16)*t + (0)*t^2)≠0 := by
  intro h
  first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_40 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (6 + (-8)*t + (-8)*t^2)≠0 := by
  intro h
  have e : ((-16)*t+(-8)-(16))*((-16)*t+(-8)+(16))=0 := by
    linear_combination (-32)*h
  rcases mul_eq_zero.mp e with e|e <;> first | linarith | exact q4 (by linarith) | exact q5 (by linarith)

theorem nonzero_41 (t : ℚ) (lo : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) : (12 + (-54)*t + (48)*t^2)≠0 := by
  apply no_quadratic
  norm_num

end CollisionTwoSections

namespace CollisionTwoSections

private theorem bounded_scale {k P w : ℚ} (hk : 0<k) (lo : 0<6*P+w) (hi : 0<6*P-w) :
    |k*w/6|<k*P := by
  apply abs_lt.mpr
  constructor <;> nlinarith only [mul_pos hk lo,mul_pos hk hi]

private theorem distinct_scale {k x y d : ℚ} (hk : 0<k) (hd : d≠0) (e : d=x-y) :
    k*x/6≠k*y/6 := by
  intro h
  apply hd
  rw [e,sub_eq_zero]
  exact mul_left_cancel₀ hk.ne' (by linarith only [h])

theorem geometry_1 (k t : ℚ) (hk : 0<k) (ht : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) :
    let P := k*(1 + (0)*t + (-2)*t^2)
    let a := k*(0 + (-6)*t + (0)*t^2)/6
    let b := k*(6 + (-24)*t + (24)*t^2)/6
    let c := k*(-6 + (30)*t + (-24)*t^2)/6
    let u := k*(-6 + (10)*t + (0)*t^2)/6
    let v := k*(0 + (-2)*t + (8)*t^2)/6
    let w := k*(6 + (-8)*t + (-8)*t^2)/6
    (|a|<P ∧ |b|<P ∧ |c|<P ∧ |u|<P ∧ |v|<P ∧ |w|<P) ∧
    (a≠0 ∧ b≠0 ∧ c≠0 ∧ u≠0 ∧ v≠0 ∧ w≠0) ∧
    (a≠b ∧ a≠c ∧ b≠c ∧ u≠v ∧ u≠w ∧ v≠w) ∧
    (a≠u ∧ a≠v ∧ a≠w) ∧
    a*b*c*(P^2+u*v+v*w+u*w)=u*v*w*(P^2+a*b+b*c+a*c) := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · apply bounded_scale hk
      · calc
          0 < (6 + (-6)*t + (-12)*t^2) := bound_14 t ht hi
          _ = _ := by ring
      · calc
          0 < (6 + (6)*t + (-12)*t^2) := bound_19 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (12 + (-24)*t + (12)*t^2) := bound_27 t ht hi
          _ = _ := by ring
      · calc
          0 < (0 + (24)*t + (-36)*t^2) := bound_6 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (0 + (30)*t + (-36)*t^2) := bound_7 t ht hi
          _ = _ := by ring
      · calc
          0 < (12 + (-30)*t + (12)*t^2) := bound_26 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (0 + (10)*t + (-12)*t^2) := bound_2 t ht hi
          _ = _ := by ring
      · calc
          0 < (12 + (-10)*t + (-12)*t^2) := bound_31 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (6 + (-2)*t + (-4)*t^2) := bound_15 t ht hi
          _ = _ := by ring
      · calc
          0 < (6 + (2)*t + (-20)*t^2) := bound_18 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (12 + (-8)*t + (-20)*t^2) := bound_32 t ht hi
          _ = _ := by ring
      · calc
          0 < (0 + (8)*t + (-4)*t^2) := bound_1 t ht hi
          _ = _ := by ring
  · exact ⟨div_ne_zero (mul_ne_zero hk.ne' (nonzero_26 t ht hi q4 q5)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_37 t ht hi q4 q5)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_17 t ht hi q4 q5)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_8 t ht hi q4 q5)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_28 t ht hi q4 q5)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_40 t ht hi q4 q5)) (by norm_num)⟩
  · exact ⟨distinct_scale hk (nonzero_11 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_36 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_41 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_10 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_1 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_7 t ht hi q4 q5) (by ring)⟩
  · exact ⟨distinct_scale hk (nonzero_39 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_27 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_6 t ht hi q4 q5) (by ring)⟩
  · ring

theorem geometry_2 (k t : ℚ) (hk : 0<k) (ht : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) :
    let P := k*(1 + (0)*t + (-2)*t^2)
    let a := k*(-6 + (18)*t + (-12)*t^2)/6
    let b := k*(0 + (0)*t + (12)*t^2)/6
    let c := k*(6 + (-18)*t + (0)*t^2)/6
    let u := k*(-2 + (-6)*t + (8)*t^2)/6
    let v := k*(2 + (-10)*t + (12)*t^2)/6
    let w := k*(0 + (16)*t + (-20)*t^2)/6
    (|a|<P ∧ |b|<P ∧ |c|<P ∧ |u|<P ∧ |v|<P ∧ |w|<P) ∧
    (a≠0 ∧ b≠0 ∧ c≠0 ∧ u≠0 ∧ v≠0 ∧ w≠0) ∧
    (a≠b ∧ a≠c ∧ b≠c ∧ u≠v ∧ u≠w ∧ v≠w) ∧
    (a≠u ∧ a≠v ∧ a≠w) ∧
    a*b*c*(P^2+u*v+v*w+u*w)=u*v*w*(P^2+a*b+b*c+a*c) := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · apply bounded_scale hk
      · calc
          0 < (0 + (18)*t + (-24)*t^2) := bound_3 t ht hi
          _ = _ := by ring
      · calc
          0 < (12 + (-18)*t + (0)*t^2) := bound_30 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (6 + (0)*t + (0)*t^2) := bound_17 t ht hi
          _ = _ := by ring
      · calc
          0 < (6 + (0)*t + (-24)*t^2) := bound_16 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (12 + (-18)*t + (-12)*t^2) := bound_29 t ht hi
          _ = _ := by ring
      · calc
          0 < (0 + (18)*t + (-12)*t^2) := bound_4 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (4 + (-6)*t + (-4)*t^2) := bound_8 t ht hi
          _ = _ := by ring
      · calc
          0 < (8 + (6)*t + (-20)*t^2) := bound_25 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (8 + (-10)*t + (0)*t^2) := bound_22 t ht hi
          _ = _ := by ring
      · calc
          0 < (4 + (10)*t + (-24)*t^2) := bound_11 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (6 + (16)*t + (-32)*t^2) := bound_21 t ht hi
          _ = _ := by ring
      · calc
          0 < (6 + (-16)*t + (8)*t^2) := bound_12 t ht hi
          _ = _ := by ring
  · exact ⟨div_ne_zero (mul_ne_zero hk.ne' (nonzero_12 t ht hi q4 q5)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_29 t ht hi q4 q5)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_38 t ht hi q4 q5)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_24 t ht hi q4 q5)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_34 t ht hi q4 q5)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_31 t ht hi q4 q5)) (by norm_num)⟩
  · exact ⟨distinct_scale hk (nonzero_11 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_2 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_13 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_18 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_22 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_32 t ht hi q4 q5) (by ring)⟩
  · exact ⟨distinct_scale hk (nonzero_20 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_4 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_6 t ht hi q4 q5) (by ring)⟩
  · ring

theorem geometry_3 (k t : ℚ) (hk : 0<k) (ht : 0<t) (hi : t<293/1000)
    (q4 : t≠1/4) (q5 : t≠1/5) :
    let P := k*(1 + (0)*t + (-2)*t^2)
    let a := k*(-6 + (24)*t + (-36)*t^2)/6
    let b := k*(0 + (0)*t + (12)*t^2)/6
    let c := k*(6 + (-24)*t + (24)*t^2)/6
    let u := k*(-2 + (-4)*t + (12)*t^2)/6
    let v := k*(2 + (-8)*t + (12)*t^2)/6
    let w := k*(0 + (12)*t + (-24)*t^2)/6
    (|a|<P ∧ |b|<P ∧ |c|<P ∧ |u|<P ∧ |v|<P ∧ |w|<P) ∧
    (a≠0 ∧ b≠0 ∧ c≠0 ∧ u≠0 ∧ v≠0 ∧ w≠0) ∧
    (a≠b ∧ a≠c ∧ b≠c ∧ u≠v ∧ u≠w ∧ v≠w) ∧
    (a≠u ∧ a≠v ∧ a≠w) ∧
    a*b*c*(P^2+u*v+v*w+u*w)=u*v*w*(P^2+a*b+b*c+a*c) := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · apply bounded_scale hk
      · calc
          0 < (0 + (24)*t + (-48)*t^2) := bound_5 t ht hi
          _ = _ := by ring
      · calc
          0 < (12 + (-24)*t + (24)*t^2) := bound_28 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (6 + (0)*t + (0)*t^2) := bound_17 t ht hi
          _ = _ := by ring
      · calc
          0 < (6 + (0)*t + (-24)*t^2) := bound_16 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (12 + (-24)*t + (12)*t^2) := bound_27 t ht hi
          _ = _ := by ring
      · calc
          0 < (0 + (24)*t + (-36)*t^2) := bound_6 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (4 + (-4)*t + (0)*t^2) := bound_9 t ht hi
          _ = _ := by ring
      · calc
          0 < (8 + (4)*t + (-24)*t^2) := bound_24 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (8 + (-8)*t + (0)*t^2) := bound_23 t ht hi
          _ = _ := by ring
      · calc
          0 < (4 + (8)*t + (-24)*t^2) := bound_10 t ht hi
          _ = _ := by ring
    · apply bounded_scale hk
      · calc
          0 < (6 + (12)*t + (-36)*t^2) := bound_20 t ht hi
          _ = _ := by ring
      · calc
          0 < (6 + (-12)*t + (12)*t^2) := bound_13 t ht hi
          _ = _ := by ring
  · exact ⟨div_ne_zero (mul_ne_zero hk.ne' (nonzero_15 t ht hi q4 q5)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_29 t ht hi q4 q5)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_37 t ht hi q4 q5)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_25 t ht hi q4 q5)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_35 t ht hi q4 q5)) (by norm_num),
      div_ne_zero (mul_ne_zero hk.ne' (nonzero_30 t ht hi q4 q5)) (by norm_num)⟩
  · exact ⟨distinct_scale hk (nonzero_14 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_3 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_16 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_19 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_23 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_33 t ht hi q4 q5) (by ring)⟩
  · exact ⟨distinct_scale hk (nonzero_21 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_5 t ht hi q4 q5) (by ring),
      distinct_scale hk (nonzero_9 t ht hi q4 q5) (by ring)⟩
  · ring

end CollisionTwoSections

namespace CollisionTwoSections
open OMA.S_mo_315313

theorem lift_1 {p : ℕ} (hp : p.Prime) {B Y : ℤ} {k t : ℚ}
    (hk : 0<k) (ht : 0<t) (hi : t<293/1000) (q4 : t≠1/4) (q5 : t≠1/5)
    (pEq : (p:ℚ)=k*(1-2*t^2)) (bEq : (B:ℚ)=k*(1-2*t+2*t^2)) (yEq : (Y:ℚ)=k*(1-4*t+2*t^2))
    (db : (6:ℤ)∣(-3*(p:ℤ)+6*(B:ℤ)+3*(Y:ℤ)))
    (dc : (6:ℤ)∣(3*(p:ℤ)-3*(B:ℤ)-6*(Y:ℤ)))
    (dv : (6:ℤ)∣(-2*(p:ℤ)+3*(B:ℤ)-(Y:ℤ)))
    (dw : (6:ℤ)∣(5*(p:ℤ)-2*(B:ℤ)+3*(Y:ℤ)))
    : ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  let a : ℚ := k*(0 + (-6)*t + (0)*t^2)/6
  let b : ℚ := k*(6 + (-24)*t + (24)*t^2)/6
  let c : ℚ := k*(-6 + (30)*t + (-24)*t^2)/6
  let u : ℚ := k*(-6 + (10)*t + (0)*t^2)/6
  let v : ℚ := k*(0 + (-2)*t + (8)*t^2)/6
  let w : ℚ := k*(6 + (-8)*t + (-8)*t^2)/6
  have ib : ∃ z : ℤ, (z:ℚ)=b := by
    obtain ⟨z,hz⟩ := db
    have h : -3*(p:ℚ)+6*(B:ℚ)+3*(Y:ℚ)=6*(z:ℚ) := by exact_mod_cast hz
    simp only [pEq,bEq,yEq] at h
    exact ⟨z,by dsimp [b]; linarith only [h]⟩
  have ic : ∃ z : ℤ, (z:ℚ)=c := by
    obtain ⟨z,hz⟩ := dc
    have h : 3*(p:ℚ)-3*(B:ℚ)-6*(Y:ℚ)=6*(z:ℚ) := by exact_mod_cast hz
    simp only [pEq,bEq,yEq] at h
    exact ⟨z,by dsimp [c]; linarith only [h]⟩
  have iv : ∃ z : ℤ, (z:ℚ)=v := by
    obtain ⟨z,hz⟩ := dv
    have h : -2*(p:ℚ)+3*(B:ℚ)-(Y:ℚ)=6*(z:ℚ) := by exact_mod_cast hz
    simp only [pEq,bEq,yEq] at h
    exact ⟨z,by dsimp [v]; linarith only [h]⟩
  have iw : ∃ z : ℤ, (z:ℚ)=w := by
    obtain ⟨z,hz⟩ := dw
    have h : 5*(p:ℚ)-2*(B:ℚ)+3*(Y:ℚ)=6*(z:ℚ) := by exact_mod_cast hz
    simp only [pEq,bEq,yEq] at h
    exact ⟨z,by dsimp [w]; linarith only [h]⟩
  apply make_row hp (a:=a) (u:=u) ib ic iv iw (by dsimp [a,b,c]; ring) (by dsimp [u,v,w]; ring)
  rw [pEq,show 1-2*t^2=1+0*t+(-2)*t^2 by ring]
  exact geometry_1 k t hk ht hi q4 q5

theorem lift_2 {p : ℕ} (hp : p.Prime) {B Y : ℤ} {k t : ℚ}
    (hk : 0<k) (ht : 0<t) (hi : t<293/1000) (q4 : t≠1/4) (q5 : t≠1/5)
    (pEq : (p:ℚ)=k*(1-2*t^2)) (bEq : (B:ℚ)=k*(1-2*t+2*t^2)) (yEq : (Y:ℚ)=k*(1-4*t+2*t^2))
    (db : (6:ℤ)∣(-3*(p:ℤ)+6*(B:ℤ)-3*(Y:ℤ)))
    (dc : (6:ℤ)∣(3*(p:ℤ)-3*(B:ℤ)+6*(Y:ℤ)))
    (dv : (6:ℤ)∣(-2*(p:ℤ)+3*(B:ℤ)+(Y:ℤ)))
    (dw : (6:ℤ)∣(5*(p:ℤ)-2*(B:ℤ)-3*(Y:ℤ)))
    : ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  let a : ℚ := k*(-6 + (18)*t + (-12)*t^2)/6
  let b : ℚ := k*(0 + (0)*t + (12)*t^2)/6
  let c : ℚ := k*(6 + (-18)*t + (0)*t^2)/6
  let u : ℚ := k*(-2 + (-6)*t + (8)*t^2)/6
  let v : ℚ := k*(2 + (-10)*t + (12)*t^2)/6
  let w : ℚ := k*(0 + (16)*t + (-20)*t^2)/6
  have ib : ∃ z : ℤ, (z:ℚ)=b := by
    obtain ⟨z,hz⟩ := db
    have h : -3*(p:ℚ)+6*(B:ℚ)-3*(Y:ℚ)=6*(z:ℚ) := by exact_mod_cast hz
    simp only [pEq,bEq,yEq] at h
    exact ⟨z,by dsimp [b]; linarith only [h]⟩
  have ic : ∃ z : ℤ, (z:ℚ)=c := by
    obtain ⟨z,hz⟩ := dc
    have h : 3*(p:ℚ)-3*(B:ℚ)+6*(Y:ℚ)=6*(z:ℚ) := by exact_mod_cast hz
    simp only [pEq,bEq,yEq] at h
    exact ⟨z,by dsimp [c]; linarith only [h]⟩
  have iv : ∃ z : ℤ, (z:ℚ)=v := by
    obtain ⟨z,hz⟩ := dv
    have h : -2*(p:ℚ)+3*(B:ℚ)+(Y:ℚ)=6*(z:ℚ) := by exact_mod_cast hz
    simp only [pEq,bEq,yEq] at h
    exact ⟨z,by dsimp [v]; linarith only [h]⟩
  have iw : ∃ z : ℤ, (z:ℚ)=w := by
    obtain ⟨z,hz⟩ := dw
    have h : 5*(p:ℚ)-2*(B:ℚ)-3*(Y:ℚ)=6*(z:ℚ) := by exact_mod_cast hz
    simp only [pEq,bEq,yEq] at h
    exact ⟨z,by dsimp [w]; linarith only [h]⟩
  apply make_row hp (a:=a) (u:=u) ib ic iv iw (by dsimp [a,b,c]; ring) (by dsimp [u,v,w]; ring)
  rw [pEq,show 1-2*t^2=1+0*t+(-2)*t^2 by ring]
  exact geometry_2 k t hk ht hi q4 q5

theorem lift_3 {p : ℕ} (hp : p.Prime) {B Y : ℤ} {k t : ℚ}
    (hk : 0<k) (ht : 0<t) (hi : t<293/1000) (q4 : t≠1/4) (q5 : t≠1/5)
    (pEq : (p:ℚ)=k*(1-2*t^2)) (bEq : (B:ℚ)=k*(1-2*t+2*t^2)) (yEq : (Y:ℚ)=k*(1-4*t+2*t^2))
    (db : (6:ℤ)∣(-3*(p:ℤ)+6*(B:ℤ)-3*(Y:ℤ)))
    (dc : (6:ℤ)∣(-3*(p:ℤ)+6*(B:ℤ)+3*(Y:ℤ)))
    (dv : (6:ℤ)∣(-2*(p:ℤ)+4*(B:ℤ)))
    (dw : (6:ℤ)∣(6*(p:ℤ)-6*(B:ℤ)))
    : ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  let a : ℚ := k*(-6 + (24)*t + (-36)*t^2)/6
  let b : ℚ := k*(0 + (0)*t + (12)*t^2)/6
  let c : ℚ := k*(6 + (-24)*t + (24)*t^2)/6
  let u : ℚ := k*(-2 + (-4)*t + (12)*t^2)/6
  let v : ℚ := k*(2 + (-8)*t + (12)*t^2)/6
  let w : ℚ := k*(0 + (12)*t + (-24)*t^2)/6
  have ib : ∃ z : ℤ, (z:ℚ)=b := by
    obtain ⟨z,hz⟩ := db
    have h : -3*(p:ℚ)+6*(B:ℚ)-3*(Y:ℚ)=6*(z:ℚ) := by exact_mod_cast hz
    simp only [pEq,bEq,yEq] at h
    exact ⟨z,by dsimp [b]; linarith only [h]⟩
  have ic : ∃ z : ℤ, (z:ℚ)=c := by
    obtain ⟨z,hz⟩ := dc
    have h : -3*(p:ℚ)+6*(B:ℚ)+3*(Y:ℚ)=6*(z:ℚ) := by exact_mod_cast hz
    simp only [pEq,bEq,yEq] at h
    exact ⟨z,by dsimp [c]; linarith only [h]⟩
  have iv : ∃ z : ℤ, (z:ℚ)=v := by
    obtain ⟨z,hz⟩ := dv
    have h : -2*(p:ℚ)+4*(B:ℚ)=6*(z:ℚ) := by exact_mod_cast hz
    simp only [pEq,bEq,yEq] at h
    exact ⟨z,by dsimp [v]; linarith only [h]⟩
  have iw : ∃ z : ℤ, (z:ℚ)=w := by
    obtain ⟨z,hz⟩ := dw
    have h : 6*(p:ℚ)-6*(B:ℚ)=6*(z:ℚ) := by exact_mod_cast hz
    simp only [pEq,bEq,yEq] at h
    exact ⟨z,by dsimp [w]; linarith only [h]⟩
  apply make_row hp (a:=a) (u:=u) ib ic iv iw (by dsimp [a,b,c]; ring) (by dsimp [u,v,w]; ring)
  rw [pEq,show 1-2*t^2=1+0*t+(-2)*t^2 by ring]
  exact geometry_3 k t hk ht hi q4 q5

end CollisionTwoSections

namespace CollisionTwoSections
open OMA.S_mo_315313

theorem split_two {p : ℕ} (hp : p.Prime) (large : 11<p) (mod8 : p%8=1 ∨ p%8=7) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  by_cases special : p=23
  · subst p
    exact ⟨(8,25,36),(10,27,32),by unfold Admissible; decide,by unfold Admissible; decide,
      by decide,by norm_num [f]⟩
  obtain ⟨B,Y,hB,hY,hYB,hBP,norm⟩ := CollisionPellTwo.small_pell hp large
    (Norm2.represent hp large (TripleCollisions.exists_sq_two hp large mod8))
  obtain ⟨k,t,hk,ht,hi,pEq,bEq,yEq⟩ := parameters (P:=(p:ℚ)) (B:=(B:ℚ)) (Y:=(Y:ℚ))
    (by exact_mod_cast hY) (by exact_mod_cast hYB) (by exact_mod_cast hBP) (by exact_mod_cast norm)
  obtain ⟨q4,q5⟩ := exceptional hp large special pEq bEq yEq
  rcases TripleCollisions.split_two_residue_rows hp large B Y norm with
    ⟨_,_,hb,hc,hv,hw⟩ | ⟨_,_,hb,hc,hv,hw⟩ | ⟨_,_,hb,hc,hv,hw⟩
  · exact lift_1 hp hk ht hi q4 q5 pEq bEq yEq hb hc hv hw
  · exact lift_2 hp hk ht hi q4 q5 pEq bEq yEq hb hc hv hw
  · exact lift_3 hp hk ht hi q4 q5 pEq bEq yEq hb hc hv hw

end CollisionTwoSections

namespace CollisionSix
open OMA.S_mo_315313

theorem of_certificate {p : ℕ} (hp : p.Prime) (large : 11<p) {B Y : ℤ}
    (pos : 0<Y) (yb : Y<B) (bp : B<p) (norm : 3*B^2-2*Y^2=(p:ℤ)^2) (div : 3∣B) :
    ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t := by
  obtain ⟨a,ba⟩ := div
  have odd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  have mod4 : 3*(B:ZMod 4)^2-2*(Y:ZMod 4)^2=(p:ZMod 4)^2 := by
    simpa using congrArg (fun z : ℤ => (z:ZMod 4)) norm
  rw [hk] at mod4
  push_cast at mod4
  have table : ∀ (b y k : ZMod 4), 3*b^2-2*y^2=(2*k+1)^2 →
      (b=1 ∨ b=3) ∧ (y=1 ∨ y=3) := by decide
  have parity (t : ℤ) (h : (t:ZMod 4)=1 ∨ (t:ZMod 4)=3) : t%2=1 := by
    rcases h with h|h
    · have := (ZMod.intCast_eq_intCast_iff' t 1 4).mp h; omega
    · have := (ZMod.intCast_eq_intCast_iff' t 3 4).mp h; omega
  obtain ⟨b4,y4⟩ := table _ _ _ mod4
  have bo := parity _ b4
  have yo := parity _ y4
  let x := (B-Y)/2
  let v := (B+Y)/2
  let d := ((p:ℤ)-a)/2
  have ex : 2*x=B-Y := by dsimp [x]; omega
  have ev : 2*v=B+Y := by dsimp [v]; omega
  have ed : 2*d=(p:ℤ)-a := by dsimp [d]; omega
  have xp : 0<x := by omega
  have xv : x<v := by omega
  have ap : 0<a := by omega
  have ad : a<d := by omega
  have vp : 0<v := by omega
  have dp : 0<d := by omega
  have xvP : x+v<p := by omega
  have adP : a+d<p := by omega
  have aP : a<p := by omega
  have first : 3*x*v*(x+v)=a*((p:ℤ)^2-x^2-x*v-v^2) := by
    have rb : B=x+v := by omega
    have ry : Y=v-x := by omega
    rw [rb,ry] at norm
    rw [show x+v=3*a by omega]
    linear_combination a*norm
  have second : 3*a*d*(a+d)=a*((p:ℤ)^2-a^2-a*d-d^2) := by
    rw [show (p:ℤ)=2*d+a by omega]; ring
  refine ⟨_,_,CollisionWitness.valid hp xp xv xvP,CollisionWitness.valid hp ap ad adP,?_,
    (CollisionWitness.value xp vp xvP aP first).trans (CollisionWitness.value ap dp adP aP second).symm⟩
  intro same
  have h := congrArg Prod.fst same
  change ((p:ℤ)-x-v).toNat=((p:ℤ)-a-d).toNat at h
  have bad : (5:ℤ)∣(p:ℤ) := ⟨a,by omega⟩
  have five : 5∣p := by exact_mod_cast bad
  rcases (Nat.dvd_prime hp).mp five with h|h <;> omega

end CollisionSix

namespace OMA.R_mo_315313_R1
open OMA.S_mo_315313

/-- The first remaining residue class, after excluding the bounded norm certificates. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 11 < p → p%24=5 →
  (¬ ∃ B Y : ℤ, 0<Y ∧ Y<B ∧ B<p ∧ 3*B^2-2*Y^2=(p:ℤ)^2 ∧ 3∣B) →
  ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t

/-- The second remaining residue class, after excluding the bounded norm certificates. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 11 < p → p%24=19 →
  (¬ ∃ B Y : ℤ, 0<Y ∧ Y<B ∧ B<p ∧ 3*B^2-2*Y^2=(p:ℤ)^2 ∧ 3∣B) →
  ∃ s t : ℕ × ℕ × ℕ, Admissible p s ∧ Admissible p t ∧ s≠t ∧ f p s=f p t

theorem main : H1 → H2 → type_of% @OMA.S_mo_315313.main := by
  intro five nineteen p hp large
  by_cases three : p%12=1 ∨ p%12=11
  · exact CollisionWitness.of_pell hp large (CollisionPell.small_pell hp large
      (Norm3.represent hp large (TripleCollisions.exists_sq_three hp large three)))
  by_cases two : p%8=1 ∨ p%8=7
  · exact CollisionTwoSections.split_two hp large two
  by_cases six : ∃ B Y : ℤ, 0<Y ∧ Y<B ∧ B<p ∧ 3*B^2-2*Y^2=(p:ℤ)^2 ∧ 3∣B
  · obtain ⟨B,Y,pos,yb,bp,norm,div⟩ := six
    exact CollisionSix.of_certificate hp large pos yb bp norm div
  by_cases hf : p%24=5
  · exact five p hp large hf six
  apply nineteen p hp large _ six
  have odd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have nd : ¬3∣p := fun d => by rcases (Nat.dvd_prime hp).mp d with h|h <;> omega
  have table : ∀ r : Fin 24, r.val%2=1 → r.val%3≠0 →
      ¬(r.val%12=1 ∨ r.val%12=11) → ¬(r.val%8=1 ∨ r.val%8=7) → r.val≠5 → r.val=19 := by decide
  apply table ⟨p%24,Nat.mod_lt _ (by decide)⟩ _ _ _ _ hf
  · simpa only [Nat.mod_mod_of_dvd p (by decide : 2∣24)] using odd
  · simpa only [Nat.mod_mod_of_dvd p (by decide : 3∣24)] using (fun h => nd (Nat.dvd_of_mod_eq_zero h) : p%3≠0)
  · simpa only [Nat.mod_mod_of_dvd p (by decide : 12∣24)] using three
  · simpa only [Nat.mod_mod_of_dvd p (by decide : 8∣24)] using two

end OMA.R_mo_315313_R1
