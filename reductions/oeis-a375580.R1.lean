import OMAStatements.S_oeis_a375580

/-!
# Reducing the positive cube-product partition conjecture to two prime classes

Multiplying all three parts by a positive integer preserves the cube-product condition.
A checked finite witness table handles small factors. For primes we use the classical
Eisenstein and real quadratic norm forms, giving partitions of shapes
`(u², uv, v²)` or `(u², 4uv, 2v²)`. This leaves only the two specified residue classes.
-/
open OMA.S_oeis_a375580
namespace CubeParts

theorem of_sorted {n x y z k : ℕ} (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hs : x+y+z=n) (hp : x*y*z=k^3) : 0 < a n := by
  have hkn : k ≤ n := by
    by_contra! h
    have lt : n^3 < k^3 := Nat.pow_lt_pow_left h (by decide)
    have le : x*y*z ≤ n*n*n := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    nlinarith
  unfold a
  apply (Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mpr
  refine ⟨x, Finset.mem_Icc.mpr ⟨hx,by omega⟩, Finset.card_pos.mpr ⟨y,?_⟩⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨hxy,by omega⟩,k,hkn,?_⟩
  rwa [show n-x-y=z by omega]

theorem of_parts {n x y z k : ℕ} (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hs : x+y+z=n) (hp : x*y*z=k^3) : 0<a n := by
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · exact of_sorted hx hxy hyz hs hp
    · rcases le_total x z with hxz | hzx
      · exact of_sorted hx hxz hzy (by omega) (by simpa only [mul_assoc,mul_comm,mul_left_comm] using hp)
      · exact of_sorted hz hzx hxy (by omega) (by simpa only [mul_assoc,mul_comm,mul_left_comm] using hp)
  · rcases le_total x z with hxz | hzx
    · exact of_sorted hy hyx hxz (by omega) (by simpa only [mul_assoc,mul_comm,mul_left_comm] using hp)
    · rcases le_total y z with hyz | hzy
      · exact of_sorted hy hyz hzx (by omega) (by simpa only [mul_assoc,mul_comm,mul_left_comm] using hp)
      · exact of_sorted hz hzy hyx (by omega) (by simpa only [mul_assoc,mul_comm,mul_left_comm] using hp)

theorem extract {n : ℕ} (h : 0 < a n) : ∃ x y z k : ℕ, 0<x ∧ x≤y ∧ y≤z ∧ x+y+z=n ∧ x*y*z=k^3 := by
  unfold a at h
  obtain ⟨x,hx,hy⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h
  obtain ⟨y,hy⟩ := Finset.card_pos.mp hy
  obtain ⟨hyr,k,_,hk⟩ := Finset.mem_filter.mp hy
  obtain ⟨hx1,hxn⟩ := Finset.mem_Icc.mp hx
  obtain ⟨hxy,hyn⟩ := Finset.mem_Icc.mp hyr
  exact ⟨x,y,n-x-y,k,hx1,hxy,by omega,by omega,hk⟩

theorem multiple {n : ℕ} (h : 0 < a n) {c : ℕ} (hc : 0<c) : 0<a (n*c) := by
  obtain ⟨x,y,z,k,hx,hxy,hyz,hs,hp⟩ := extract h
  apply of_sorted (x:=x*c) (y:=y*c) (z:=z*c) (k:=k*c) (Nat.mul_pos hx hc)
      (Nat.mul_le_mul_right _ hxy) (Nat.mul_le_mul_right _ hyz)
  · rw [←hs]; ring
  · rw [mul_pow, ←hp]; ring

end CubeParts


namespace CubeParts

private def exceptions : List ℕ := [2,4,5,8,11,16,22,32,44,88,176]

-- Each entry lists two parts and the cube root. The sum determines the third part.
private def cert : ℕ → ℕ × ℕ × ℕ
  | 3 => (1,1,1)
  | 6 => (2,2,2)
  | 7 => (1,2,2)
  | 9 => (3,3,3)
  | 10 => (1,1,2)
  | 12 => (4,4,4)
  | 13 => (1,3,3)
  | 14 => (2,4,4)
  | 15 => (5,5,5)
  | 17 => (1,8,4)
  | 18 => (6,6,6)
  | 19 => (4,6,6)
  | 20 => (2,2,4)
  | 21 => (1,4,4)
  | 23 => (2,9,6)
  | 24 => (8,8,8)
  | 25 => (3,4,6)
  | 26 => (2,6,6)
  | 27 => (9,9,9)
  | 28 => (4,8,8)
  | 29 => (1,1,3)
  | 30 => (3,3,6)
  | 31 => (1,5,5)
  | 33 => (2,4,6)
  | 34 => (1,9,6)
  | 35 => (1,2,4)
  | 36 => (1,8,6)
  | 37 => (9,12,12)
  | 38 => (5,8,10)
  | 39 => (3,9,9)
  | 40 => (4,4,8)
  | 41 => (2,3,6)
  | 42 => (2,8,8)
  | 43 => (1,6,6)
  | 45 => (15,15,15)
  | 46 => (4,18,12)
  | 47 => (2,20,10)
  | 48 => (16,16,16)
  | 49 => (1,16,8)
  | 50 => (5,5,10)
  | 51 => (3,24,12)
  | 52 => (4,12,12)
  | 53 => (3,18,12)
  | 54 => (18,18,18)
  | 55 => (1,27,9)
  | 56 => (8,16,16)
  | 57 => (1,7,7)
  | 58 => (2,2,6)
  | 59 => (1,4,6)
  | 60 => (6,6,12)
  | 61 => (2,27,12)
  | 62 => (2,10,10)
  | 63 => (3,12,12)
  | 64 => (7,8,14)
  | 65 => (5,15,15)
  | 66 => (1,1,4)
  | 67 => (4,14,14)
  | 68 => (2,18,12)
  | 69 => (6,27,18)
  | 70 => (2,4,8)
  | 71 => (1,20,10)
  | 72 => (2,16,12)
  | 73 => (1,8,8)
  | 74 => (18,24,24)
  | 75 => (9,12,18)
  | 76 => (1,3,6)
  | 77 => (11,22,22)
  | 78 => (6,18,18)
  | 79 => (2,28,14)
  | 80 => (8,8,16)
  | 81 => (27,27,27)
  | 82 => (4,6,12)
  | 83 => (3,8,12)
  | 84 => (4,16,16)
  | 85 => (1,36,12)
  | 86 => (2,12,12)
  | 87 => (1,32,12)
  | 89 => (5,9,15)
  | 90 => (9,9,18)
  | 91 => (1,9,9)
  | 92 => (1,27,12)
  | 93 => (3,15,15)
  | 94 => (4,40,20)
  | 95 => (14,32,28)
  | 96 => (32,32,32)
  | 97 => (1,24,12)
  | 98 => (2,32,16)
  | 99 => (6,12,18)
  | 100 => (10,10,20)
  | 101 => (15,36,30)
  | 102 => (3,27,18)
  | 103 => (4,18,18)
  | 104 => (8,24,24)
  | 105 => (3,6,12)
  | 106 => (1,49,14)
  | 107 => (2,5,10)
  | 108 => (3,24,18)
  | 109 => (4,7,14)
  | 110 => (2,54,18)
  | 111 => (1,2,6)
  | 112 => (15,25,30)
  | 113 => (8,49,28)
  | 114 => (2,14,14)
  | 115 => (1,18,12)
  | 116 => (4,4,12)
  | 117 => (9,27,27)
  | 118 => (2,8,12)
  | 119 => (2,36,18)
  | 120 => (7,49,28)
  | 121 => (1,45,15)
  | 122 => (4,54,24)
  | 123 => (6,9,18)
  | 124 => (4,20,20)
  | 125 => (1,16,12)
  | 126 => (6,24,24)
  | 127 => (1,1,5)
  | 128 => (8,45,30)
  | 129 => (1,64,16)
  | 130 => (10,30,30)
  | 131 => (2,4,10)
  | 132 => (2,2,8)
  | 133 => (1,4,8)
  | 134 => (1,8,10)
  | 135 => (45,45,45)
  | 136 => (4,36,24)
  | 137 => (2,27,18)
  | 138 => (12,54,36)
  | 139 => (3,64,24)
  | 140 => (4,8,16)
  | 141 => (6,60,30)
  | 142 => (2,40,20)
  | 143 => (10,25,30)
  | 144 => (4,32,24)
  | 145 => (4,16,20)
  | 146 => (2,16,16)
  | 147 => (3,48,24)
  | 148 => (36,48,48)
  | 149 => (9,12,24)
  | 150 => (15,15,30)
  | 151 => (3,4,12)
  | 152 => (2,6,12)
  | 153 => (1,27,15)
  | 154 => (1,72,18)
  | 155 => (5,25,25)
  | 156 => (12,36,36)
  | 157 => (1,12,12)
  | 158 => (4,56,28)
  | 159 => (2,32,20)
  | 160 => (8,27,30)
  | 161 => (1,25,15)
  | 162 => (54,54,54)
  | 163 => (1,54,18)
  | 164 => (8,12,24)
  | 165 => (3,81,27)
  | 166 => (6,16,24)
  | 167 => (2,44,22)
  | 168 => (8,25,30)
  | 169 => (4,75,30)
  | 170 => (2,72,24)
  | 171 => (3,21,21)
  | 172 => (4,24,24)
  | 173 => (12,63,42)
  | 174 => (2,64,24)
  | 175 => (4,9,18)
  | 220 => (4,108,36)
  | 242 => (2,90,30)
  | 256 => (16,90,60)
  | 352 => (1,8,14)
  | 440 => (8,216,72)
  | 484 => (4,180,60)
  | 512 => (32,180,120)
  | 704 => (2,16,28)
  | 880 => (16,432,144)
  | 968 => (8,360,120)
  | 1024 => (64,360,240)
  | 1408 => (4,32,56)
  | 1936 => (16,720,240)
  | 2816 => (8,64,112)
  | 3872 => (3,1125,210)
  | 5632 => (7,441,252)
  | 7744 => (6,2250,420)
  | 15488 => (12,4500,840)
  | 30976 => (24,9000,1680)
  | _ => (0,0,0)

private def checks (n : ℕ) : Bool :=
  let (x,y,k) := cert n
  decide (0 < x ∧ x ≤ y ∧ y ≤ n-x-y ∧ x+y ≤ n ∧ x*y*(n-x-y) = k^3)

private theorem checked {n : ℕ} (h : checks n = true) : 0 < OMA.S_oeis_a375580.a n := by
  unfold checks at h
  generalize cert n = t at h
  rcases t with ⟨x,y,k⟩
  simp only [decide_eq_true_eq] at h
  exact of_sorted h.1 h.2.1 h.2.2.1 (by omega) h.2.2.2.2

set_option maxRecDepth 12000 in
private theorem smallTable : ∀ i : Fin 177,
    i.val < 2 ∨ i.val ∈ exceptions ∨ checks i.val = true := by decide

set_option maxRecDepth 12000 in
private theorem productsTable : ∀ i j : Fin exceptions.length,
    exceptions[i]*exceptions[j] ≤ 176 ∨ checks (exceptions[i]*exceptions[j]) = true := by decide

theorem small_alternative {n : ℕ} (hn : 2 ≤ n) (hb : n ≤ 176) :
    n ∈ exceptions ∨ 0 < OMA.S_oeis_a375580.a n := by
  rcases smallTable ⟨n,by omega⟩ with hl|hm|hg
  · change n < 2 at hl
    omega
  · exact Or.inl hm
  · exact Or.inr (checked hg)

theorem exceptional_product {x y : ℕ} (hx : x ∈ exceptions) (hy : y ∈ exceptions)
    (hb : 176 < x*y) : 0 < OMA.S_oeis_a375580.a (x*y) := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hy
  exact checked ((productsTable i j).resolve_left (by simpa using hb.not_ge))

end CubeParts


/-! The prime representation in this file is classical. See M. Trifković,
    Algebraic Theory of Quadratic Numbers (2013), §1.4. -/

namespace EisensteinPrime

private theorem root (p : ℕ) (hp : p.Prime) (hc : p % 3 = 1) :
    ∃ z : ZMod p, z^2 + z + 1 = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hd : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units]
    omega
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card (G := (ZMod p)ˣ) 3 hd
  have h1 : (u : ZMod p) ≠ 1 := by
    intro h
    have he : u = 1 := Units.ext h
    simp [he] at hu
  have hpow : u^3 = 1 := by simpa [hu] using pow_orderOf_eq_one u
  have hpz : (u : ZMod p)^3 = 1 := by
    simpa only [Units.val_pow_eq_pow_val,Units.val_one] using congrArg Units.val hpow
  refine ⟨u,(mul_eq_zero.mp (show ((u : ZMod p)-1)*((u : ZMod p)^2+u+1)=0 by
    linear_combination hpz)).resolve_left (sub_ne_zero.mpr h1)⟩

private theorem not_square {p : ℕ} (hp : p.Prime) (x : ℤ) : x^2 ≠ (p:ℤ) := by
  have hi : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  intro he
  exact hi.not_isSquare ⟨x,by rw [← he,pow_two]⟩

private theorem residue {p : ℕ} (hp : p.Prime) (hc : p % 3 = 1) :
    ∃ u v : ℤ, (p:ℤ) = u^2+u*v+v^2 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨z,hz⟩ := root p hp hc
  let R := p.sqrt
  let f (a : Fin (R+1) × Fin (R+1)) : ZMod p := a.1.val - a.2.val * z
  have sizes : Fintype.card (ZMod p) < Fintype.card (Fin (R+1) × Fin (R+1)) := by
    simpa [R, pow_two] using Nat.lt_succ_sqrt' p
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f sizes
  let u : ℤ := (a.1.val : ℤ) - b.1.val
  let v : ℤ := (a.2.val : ℤ) - b.2.val
  have huv : (u : ZMod p) = (v : ZMod p)*z := by
    dsimp [f] at he
    dsimp [u,v]
    push_cast
    linear_combination he
  have hd : (p:ℤ) ∣ u^2+u*v+v^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [huv]
    linear_combination (v : ZMod p)^2 * hz
  have nonzero : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! hh
    apply hab
    apply Prod.ext <;> apply Fin.ext <;> dsimp [u,v] at hh <;> omega
  have pos : 0 < u^2+u*v+v^2 := by
    rcases nonzero with h|h
    · nlinarith [sq_pos_of_ne_zero h,sq_nonneg v,sq_nonneg (u+v)]
    · nlinarith [sq_pos_of_ne_zero h,sq_nonneg u,sq_nonneg (u+v)]
  have rsq : (R : ℤ)^2 < p := by
    have le : (R : ℤ)^2 ≤ p := by exact_mod_cast Nat.sqrt_le' p
    exact lt_of_le_of_ne le (not_square hp _)
  have ub : -(R:ℤ) ≤ u ∧ u ≤ R := by
    have h := a.1.isLt
    have h' := b.1.isLt
    dsimp [u]
    omega
  have vb : -(R:ℤ) ≤ v ∧ v ≤ R := by
    have h := a.2.isLt
    have h' := b.2.isLt
    dsimp [v]
    omega
  have hi : u^2+u*v+v^2 < 3*(p:ℤ) := by
    nlinarith [mul_nonneg (show 0 ≤ (R:ℤ)-u by omega) (show 0 ≤ (R:ℤ)+u by omega),
      mul_nonneg (show 0 ≤ (R:ℤ)-v by omega) (show 0 ≤ (R:ℤ)+v by omega),sq_nonneg (u-v)]
  obtain ⟨k,hk⟩ := hd
  have hp0 : (0:ℤ) < p := by exact_mod_cast hp.pos
  have hk0 : 0 < k := (mul_pos_iff_of_pos_left hp0).mp (hk ▸ pos)
  have hk3 : k < 3 := by
    rw [hk,mul_comm 3] at hi
    exact (mul_lt_mul_iff_right₀ hp0).mp hi
  have hp3 : (p : ZMod 3) = 1 := by
    rw [←ZMod.natCast_mod p 3,hc]
    rfl
  have mod_check : ∀ a b : ZMod 3, a^2+a*b+b^2 ≠ 2 := by decide
  have k1 : k = 1 := by
    by_contra bad
    have k2 : k=2 := by omega
    rw [k2] at hk
    have hh := congrArg (fun x : ℤ => (x : ZMod 3)) hk
    push_cast at hh
    rw [hp3] at hh
    exact mod_check _ _ (by simpa using hh)
  exact ⟨u,v,by simpa [k1] using hk.symm⟩

private theorem to_cone {u v p : ℤ} (he : p=u^2+u*v+v^2) (nonsq : ∀ x : ℤ, x^2 ≠ p) :
    ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ p=a^2+a*b+b^2 := by
  have hu : u ≠ 0 := by
    rintro rfl
    exact nonsq v (by simpa using he.symm)
  have hv : v ≠ 0 := by
    rintro rfl
    exact nonsq u (by simpa using he.symm)
  have hs : u+v ≠ 0 := by
    intro h
    have eq : v = -u := by omega
    exact nonsq u (by rw [eq] at he; linarith only [he])
  by_cases h1 : 0 < u
  · by_cases h2 : 0 < v
    · exact ⟨u,v,h1,h2,he⟩
    · by_cases h3 : 0 < u+v
      · exact ⟨u+v,-v,h3,by omega,by linarith only [he]⟩
      · exact ⟨u,-(u+v),h1,by omega,by linarith only [he]⟩
  · by_cases h2 : v < 0
    · exact ⟨-u,-v,by omega,by omega,by linarith only [he]⟩
    · by_cases h3 : 0 < u+v
      · exact ⟨u+v,-u,h3,by omega,by linarith only [he]⟩
      · exact ⟨v,-(u+v),by omega,by omega,by linarith only [he]⟩

/-- The classical positive Eisenstein representation for split rational primes. -/
theorem represent (p : ℕ) (hp : p.Prime) (hmod : p % 3 = 1) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ p = a^2+a*b+b^2 := by
  obtain ⟨u,v,he⟩ := residue hp hmod
  obtain ⟨a,b,ha,hb,h⟩ := to_cone he (not_square hp)
  refine ⟨a.toNat,b.toNat,by omega,by omega,?_⟩
  have ha' := Int.toNat_of_nonneg ha.le
  have hb' := Int.toNat_of_nonneg hb.le
  rw [←ha',←hb'] at h
  exact_mod_cast h

end EisensteinPrime


/-!
A positive-parameter form of the classical Thue box argument for split primes
in ℤ[√2]. Pablo gave the box construction in his 2015 MathOverflow answer
to question 197918. Diego's 2021 comment gives the sharp bounds on the norm.
Here the negative norm yields strictly positive parameters for the form needed
in the cube-product partition problem.
-/

namespace CubeProduct

private theorem nonzero_norm {a b : ℤ} (hne : a ≠ 0 ∨ b ≠ 0) :
    a ^ 2 ≠ 2 * b ^ 2 := by
  intro h
  have hb : b ≠ 0 := by
    intro e
    have ha : a = 0 := by simpa [e] using h
    exact hne.elim (fun x => x ha) (fun x => x e)
  have hrat : (a : ℚ)^2 = 2 * (b : ℚ)^2 := by exact_mod_cast h
  have bad : IsSquare (2 : ℚ) := by
    refine ⟨(a : ℚ)/b, ?_⟩
    field_simp
    nlinarith
  exact Nat.prime_two.prime.not_isSquare (Rat.isSquare_natCast_iff.mp bad)

private theorem box_short {p : ℕ} (hp : Nat.Prime p) (x y : Fin (p.sqrt + 1)) :
    ((x.val : ℤ) - y.val)^2 < p := by
  have xle : x.val ≤ p.sqrt := by omega
  have yle : y.val ≤ p.sqrt := by omega
  have hl : -(p.sqrt : ℤ) ≤ x.val - (y.val : ℤ) := by omega
  have hu : (x.val : ℤ) - y.val ≤ p.sqrt := by omega
  have hs : p.sqrt * p.sqrt < p := (Nat.sqrt_le _).lt_of_ne (fun e =>
    hp.prime.not_isSquare ⟨p.sqrt,e.symm⟩)
  have hs' : (p.sqrt : ℤ)*(p.sqrt : ℤ)<p := by exact_mod_cast hs
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]

/-- Positive natural representatives of each odd prime that splits in ℤ[√2]. -/
theorem prime_sqrt_two_form (p : ℕ) (hp : Nat.Prime p) (hc : p % 8 = 1 ∨ p % 8 = 7) :
    ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ p = s^2 + 4*s*t + 2*t^2 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).2 hc
  let f (u : Fin (p.sqrt+1) × Fin (p.sqrt+1)) : ZMod p := u.1.val - r*u.2.val
  have hcard : Fintype.card (ZMod p) <
      Fintype.card (Fin (p.sqrt+1) × Fin (p.sqrt+1)) := by
    simpa only [ZMod.card, Fintype.card_prod, Fintype.card_fin] using Nat.lt_succ_sqrt p
  obtain ⟨x,y,ne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let a : ℤ := (x.1.val : ℤ) - y.1.val
  let b : ℤ := (x.2.val : ℤ) - y.2.val
  have hne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    apply ne
    apply Prod.ext <;> apply Fin.ext <;> dsimp [a,b] at h <;> omega
  have hmod : (a : ZMod p) = r*(b : ZMod p) := by
    dsimp [f] at he
    push_cast [a,b]
    linear_combination he
  have hd : (p : ℤ) ∣ a^2-2*b^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    push_cast
    rw [hmod]
    linear_combination -(b : ZMod p)^2 * hr
  obtain ⟨u,hu⟩ := hd
  have ha : a^2 < p := box_short hp x.1 y.1
  have hb : b^2 < p := box_short hp x.2 y.2
  have hpos : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  have hup : u ≤ 0 := by
    by_contra! e
    nlinarith [mul_nonneg hpos.le (show 0 ≤ u-1 by omega),sq_nonneg b]
  have hlo : -1 ≤ u := by
    by_contra! e
    nlinarith [mul_nonneg hpos.le (show 0 ≤ -2-u by omega),sq_nonneg a]
  have un : u ≠ 0 := by
    intro e
    apply nonzero_norm hne
    simp [e] at hu
    linarith
  have uneg : u = -1 := by omega
  have norm : (p : ℤ) = 2*b^2-a^2 := by rw [uneg] at hu; linarith
  have lt : a.natAbs < b.natAbs := Int.natAbs_lt_iff_sq_lt.2 (by linarith)
  have nz : 0 < a.natAbs := by
    by_contra! e
    have ha0 : a = 0 := Int.natAbs_eq_zero.mp (by omega)
    rw [ha0] at norm
    have even : 2 ∣ p := by
      apply Int.natCast_dvd_natCast.mp
      exact ⟨b^2, by simpa using norm⟩
    rcases (Nat.dvd_prime hp).1 even with h|h <;> omega
  refine ⟨a.natAbs,b.natAbs-a.natAbs,nz,by omega,?_⟩
  zify [lt.le]
  nlinarith [sq_abs a, sq_abs b]

end CubeProduct


namespace OMA.R_oeis_a375580_R1
open OMA.S_oeis_a375580

/-- For primes greater than 176 in residue class 5 modulo 24, there is a
partition into three positive parts with cubic product. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 176 < p → p % 24 = 5 → 0 < a p

/-- The remaining residue class 11 modulo 24 for primes greater than 176. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 176 < p → p % 24 = 11 → 0 < a p

theorem prime_cases (h1 : H1) (h2 : H2) {p : ℕ} (hp : p.Prime)
    (hb : 176 < p) : 0 < a p := by
  by_cases hc : p % 3 = 1
  · obtain ⟨u,v,hu,hv,he⟩ := EisensteinPrime.represent p hp hc
    exact CubeParts.of_parts (x:=u^2) (y:=u*v) (z:=v^2) (k:=u*v) (by positivity)
      (by positivity) (by positivity) he.symm (by ring)
  by_cases hd : p % 8 = 1 ∨ p % 8 = 7
  · obtain ⟨u,v,hu,hv,he⟩ := CubeProduct.prime_sqrt_two_form p hp hd
    exact CubeParts.of_parts (x:=u^2) (y:=4*u*v) (z:=2*v^2) (k:=2*u*v) (by positivity)
      (by positivity) (by positivity) he.symm (by ring)
  have hodd := hp.odd_of_ne_two (by omega)
  have hmod : p % 3 ≠ 0 := by
    intro h
    have eq := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h : 3 ∣ p)
    omega
  have hh : p%24 = 5 ∨ p%24 = 11 := by
    have finite : ∀ i : Fin 24, i.val % 2 = 1 → i.val % 3 ≠ 0 → i.val % 3 ≠ 1 →
        ¬(i.val % 8 = 1 ∨ i.val % 8 = 7) → i.val = 5 ∨ i.val = 11 := by decide
    have h := finite ⟨p%24,Nat.mod_lt _ (by decide)⟩
    simp only [Nat.mod_mod_of_dvd p (by decide : 2∣24),Nat.mod_mod_of_dvd p (by decide : 3∣24),
      Nat.mod_mod_of_dvd p (by decide : 8∣24)] at h
    exact h (Nat.odd_iff.mp hodd) hmod hc hd
  exact hh.elim (h1 p hp hb) (h2 p hp hb)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a375580.main := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hb
    by_cases hp : n.Prime
    · exact prime_cases h1 h2 hp hb
    obtain ⟨x,y,hx,hy,he⟩ : ∃ x y, x<n ∧ y<n ∧ x*y=n := by
      by_contra hn
      exact hp (Nat.prime_iff_not_exists_mul_eq.mpr ⟨by omega,hn⟩)
    have hx2 : 2 ≤ x := by
      by_contra! h
      interval_cases x <;> simp_all
    have hy2 : 2 ≤ y := by
      by_contra! h
      interval_cases y <;> simp_all
    have left (h : 0 < a x) : 0 < a n := he ▸ CubeParts.multiple h (by omega : 0<y)
    have right (h : 0 < a y) : 0 < a n := by
      rw [←he,Nat.mul_comm]
      exact CubeParts.multiple h (by omega)
    by_cases hxb : 176 < x
    · exact left (ih x hx hxb)
    by_cases hyb : 176 < y
    · exact right (ih y hy hyb)
    rcases CubeParts.small_alternative hx2 (by omega) with hxe|hxg
    · rcases CubeParts.small_alternative hy2 (by omega) with hye|hyg
      · rw [←he]
        exact CubeParts.exceptional_product hxe hye (by omega)
      · exact right hyg
    · exact left hxg

end OMA.R_oeis_a375580_R1
