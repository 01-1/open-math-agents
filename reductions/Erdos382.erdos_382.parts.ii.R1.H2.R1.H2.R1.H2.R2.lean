import OMAReductions.R_Erdos382_erdos_382_parts_ii_R1_H2_R1_H2_R1
import Mathlib

/-! Gaps 16 through 18 have the explicit witness
[4347828757731537944,4347828757731537962], around the prime square 2085144781².
This extends the finite cutoff from gap 17 to gap 18. The search and the factorization
certificate were obtained independently. For the remaining widths we use rough centers
in short intervals. H1 is uniform-in-scale simultaneous smoothness of the square
shifts (the Balog--Wooley construction). H2 asks for a small translation discrepancy
on an unbounded sequence of scales, allowing a quarter of the selected mass as error.
An unconditional local density theorem supplies the translated comparison. The
finite assembly uses factor lists, as in @dogaozden's earlier work. @perturbedmuffin
proposed the smooth-center dyadic formulation for R3 in note 463767.
-- uses note #463767
-/
namespace OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R1_H2_R1_H2_R2
open Finset Filter

/-- The factor-list certificate method is also used by @dogaozden in PR #70318. -/
private theorem bounded_factors {q n p : ℕ} (hq : q.Prime) (hd : q ∣ n)
    (l : List ℕ) (prod_eq : n = l.prod) (small : ∀ a ∈ l, 0 < a ∧ a ≤ p) : q ≤ p := by
  obtain ⟨a,ha,hdvd⟩ := hq.prime.dvd_prod_iff.mp (prod_eq ▸ hd)
  exact (Nat.le_of_dvd (small a ha).1 hdvd).trans (small a ha).2

private theorem from_square {u v p : ℕ} (hu : 0 < u) (hv : 2 ≤ v) (hp : p.Prime)
    (base : p^2 ∈ Finset.Icc u v)
    (bounded : ∀ n ∈ Finset.Icc u v, ∀ q : ℕ, q.Prime → q ∣ n → q ≤ p) :
    Erdos382.LargestPrimeRepeated u v := by
  let P := ∏ n ∈ Finset.Icc u v, n
  have hP : 0 < P := Finset.prod_pos fun n hn => hu.trans_le (Finset.mem_Icc.mp hn).1
  have hsq : p^2 ∣ P := Finset.dvd_prod_of_mem _ base
  have hdiv : p ∣ P := (dvd_pow_self p two_ne_zero).trans hsq
  have hlarge : 1 < P := hp.one_lt.trans_le (Nat.le_of_dvd hP hdiv)
  have heq : P.maxPrimeFac = p := by
    apply Nat.maxPrimeFac_eq_of_dvd_of_le P p hP hp hdiv
    have hq := Nat.prime_maxPrimeFac_of_one_lt _ hlarge
    obtain ⟨n, hn, hd⟩ := (hq.prime.dvd_finsetProd_iff (fun z : ℕ => z)).mp Nat.maxPrimeFac_dvd
    exact bounded n hn _ hq hd
  refine ⟨hu,(Finset.mem_Icc.mp base).1.trans (Finset.mem_Icc.mp base).2,hv,?_⟩
  change P.maxPrimeFac^2 ∣ P
  rwa [heq]


private lemma bit_even {p g e x z : ℕ} (h : (g : ZMod p)^e = x)
    (step : (x:ZMod p)*x = z) : (g:ZMod p)^(e+e) = z := by
  rw [pow_add,h,step]

private lemma bit_odd {p g e x z : ℕ} (h : (g : ZMod p)^e = x)
    (step : (x:ZMod p)*x*g = z) : (g:ZMod p)^(e+e+1) = z := by
  rw [pow_succ,pow_add,h,step]

private lemma pow200881at1 : (11 : ZMod 200881)^1 = 11 := by simp
private lemma pow200881at2 : (11 : ZMod 200881)^2 = 121 :=
  bit_even (p:=200881) (g:=11) (e:=1) (x:=11) (z:=121) pow200881at1 (by decide +kernel)
private lemma pow200881at3 : (11 : ZMod 200881)^3 = 1331 :=
  bit_odd (p:=200881) (g:=11) (e:=1) (x:=11) (z:=1331) pow200881at1 (by decide +kernel)
private lemma pow200881at4 : (11 : ZMod 200881)^4 = 14641 :=
  bit_even (p:=200881) (g:=11) (e:=2) (x:=121) (z:=14641) pow200881at2 (by decide +kernel)
private lemma pow200881at6 : (11 : ZMod 200881)^6 = 164513 :=
  bit_even (p:=200881) (g:=11) (e:=3) (x:=1331) (z:=164513) pow200881at3 (by decide +kernel)
private lemma pow200881at8 : (11 : ZMod 200881)^8 = 18854 :=
  bit_even (p:=200881) (g:=11) (e:=4) (x:=14641) (z:=18854) pow200881at4 (by decide +kernel)
private lemma pow200881at9 : (11 : ZMod 200881)^9 = 6513 :=
  bit_odd (p:=200881) (g:=11) (e:=4) (x:=14641) (z:=6513) pow200881at4 (by decide +kernel)
private lemma pow200881at12 : (11 : ZMod 200881)^12 = 30920 :=
  bit_even (p:=200881) (g:=11) (e:=6) (x:=164513) (z:=30920) pow200881at6 (by decide +kernel)
private lemma pow200881at16 : (11 : ZMod 200881)^16 = 114827 :=
  bit_even (p:=200881) (g:=11) (e:=8) (x:=18854) (z:=114827) pow200881at8 (by decide +kernel)
private lemma pow200881at19 : (11 : ZMod 200881)^19 = 165177 :=
  bit_odd (p:=200881) (g:=11) (e:=9) (x:=6513) (z:=165177) pow200881at9 (by decide +kernel)
private lemma pow200881at24 : (11 : ZMod 200881)^24 = 53721 :=
  bit_even (p:=200881) (g:=11) (e:=12) (x:=30920) (z:=53721) pow200881at12 (by decide +kernel)
private lemma pow200881at25 : (11 : ZMod 200881)^25 = 189169 :=
  bit_odd (p:=200881) (g:=11) (e:=12) (x:=30920) (z:=189169) pow200881at12 (by decide +kernel)
private lemma pow200881at32 : (11 : ZMod 200881)^32 = 13732 :=
  bit_even (p:=200881) (g:=11) (e:=16) (x:=114827) (z:=13732) pow200881at16 (by decide +kernel)
private lemma pow200881at39 : (11 : ZMod 200881)^39 = 33571 :=
  bit_odd (p:=200881) (g:=11) (e:=19) (x:=165177) (z:=33571) pow200881at19 (by decide +kernel)
private lemma pow200881at49 : (11 : ZMod 200881)^49 = 179821 :=
  bit_odd (p:=200881) (g:=11) (e:=24) (x:=53721) (z:=179821) pow200881at24 (by decide +kernel)
private lemma pow200881at50 : (11 : ZMod 200881)^50 = 170102 :=
  bit_even (p:=200881) (g:=11) (e:=25) (x:=189169) (z:=170102) pow200881at25 (by decide +kernel)
private lemma pow200881at65 : (11 : ZMod 200881)^65 = 149739 :=
  bit_odd (p:=200881) (g:=11) (e:=32) (x:=13732) (z:=149739) pow200881at32 (by decide +kernel)
private lemma pow200881at78 : (11 : ZMod 200881)^78 = 69631 :=
  bit_even (p:=200881) (g:=11) (e:=39) (x:=33571) (z:=69631) pow200881at39 (by decide +kernel)
private lemma pow200881at98 : (11 : ZMod 200881)^98 = 179233 :=
  bit_even (p:=200881) (g:=11) (e:=49) (x:=179821) (z:=179233) pow200881at49 (by decide +kernel)
private lemma pow200881at101 : (11 : ZMod 200881)^101 = 113376 :=
  bit_odd (p:=200881) (g:=11) (e:=50) (x:=170102) (z:=113376) pow200881at50 (by decide +kernel)
private lemma pow200881at130 : (11 : ZMod 200881)^130 = 33544 :=
  bit_even (p:=200881) (g:=11) (e:=65) (x:=149739) (z:=33544) pow200881at65 (by decide +kernel)
private lemma pow200881at156 : (11 : ZMod 200881)^156 = 12345 :=
  bit_even (p:=200881) (g:=11) (e:=78) (x:=69631) (z:=12345) pow200881at78 (by decide +kernel)
private lemma pow200881at196 : (11 : ZMod 200881)^196 = 181412 :=
  bit_even (p:=200881) (g:=11) (e:=98) (x:=179233) (z:=181412) pow200881at98 (by decide +kernel)
private lemma pow200881at202 : (11 : ZMod 200881)^202 = 143948 :=
  bit_even (p:=200881) (g:=11) (e:=101) (x:=113376) (z:=143948) pow200881at101 (by decide +kernel)
private lemma pow200881at261 : (11 : ZMod 200881)^261 = 117362 :=
  bit_odd (p:=200881) (g:=11) (e:=130) (x:=33544) (z:=117362) pow200881at130 (by decide +kernel)
private lemma pow200881at313 : (11 : ZMod 200881)^313 = 37330 :=
  bit_odd (p:=200881) (g:=11) (e:=156) (x:=12345) (z:=37330) pow200881at156 (by decide +kernel)
private lemma pow200881at392 : (11 : ZMod 200881)^392 = 180395 :=
  bit_even (p:=200881) (g:=11) (e:=196) (x:=181412) (z:=180395) pow200881at196 (by decide +kernel)
private lemma pow200881at405 : (11 : ZMod 200881)^405 = 60046 :=
  bit_odd (p:=200881) (g:=11) (e:=202) (x:=143948) (z:=60046) pow200881at202 (by decide +kernel)
private lemma pow200881at523 : (11 : ZMod 200881)^523 = 145806 :=
  bit_odd (p:=200881) (g:=11) (e:=261) (x:=117362) (z:=145806) pow200881at261 (by decide +kernel)
private lemma pow200881at627 : (11 : ZMod 200881)^627 = 191433 :=
  bit_odd (p:=200881) (g:=11) (e:=313) (x:=37330) (z:=191433) pow200881at313 (by decide +kernel)
private lemma pow200881at784 : (11 : ZMod 200881)^784 = 35787 :=
  bit_even (p:=200881) (g:=11) (e:=392) (x:=180395) (z:=35787) pow200881at392 (by decide +kernel)
private lemma pow200881at810 : (11 : ZMod 200881)^810 = 109928 :=
  bit_even (p:=200881) (g:=11) (e:=405) (x:=60046) (z:=109928) pow200881at405 (by decide +kernel)
private lemma pow200881at1046 : (11 : ZMod 200881)^1046 = 153406 :=
  bit_even (p:=200881) (g:=11) (e:=523) (x:=145806) (z:=153406) pow200881at523 (by decide +kernel)
private lemma pow200881at1255 : (11 : ZMod 200881)^1255 = 5416 :=
  bit_odd (p:=200881) (g:=11) (e:=627) (x:=191433) (z:=5416) pow200881at627 (by decide +kernel)
private lemma pow200881at1569 : (11 : ZMod 200881)^1569 = 18529 :=
  bit_odd (p:=200881) (g:=11) (e:=784) (x:=35787) (z:=18529) pow200881at784 (by decide +kernel)
private lemma pow200881at1620 : (11 : ZMod 200881)^1620 = 168629 :=
  bit_even (p:=200881) (g:=11) (e:=810) (x:=109928) (z:=168629) pow200881at810 (by decide +kernel)
private lemma pow200881at2092 : (11 : ZMod 200881)^2092 = 191686 :=
  bit_even (p:=200881) (g:=11) (e:=1046) (x:=153406) (z:=191686) pow200881at1046 (by decide +kernel)
private lemma pow200881at2511 : (11 : ZMod 200881)^2511 = 48730 :=
  bit_odd (p:=200881) (g:=11) (e:=1255) (x:=5416) (z:=48730) pow200881at1255 (by decide +kernel)
private lemma pow200881at3138 : (11 : ZMod 200881)^3138 = 18212 :=
  bit_even (p:=200881) (g:=11) (e:=1569) (x:=18529) (z:=18212) pow200881at1569 (by decide +kernel)
private lemma pow200881at3240 : (11 : ZMod 200881)^3240 = 29686 :=
  bit_even (p:=200881) (g:=11) (e:=1620) (x:=168629) (z:=29686) pow200881at1620 (by decide +kernel)
private lemma pow200881at4185 : (11 : ZMod 200881)^4185 = 150126 :=
  bit_odd (p:=200881) (g:=11) (e:=2092) (x:=191686) (z:=150126) pow200881at2092 (by decide +kernel)
private lemma pow200881at5022 : (11 : ZMod 200881)^5022 = 199480 :=
  bit_even (p:=200881) (g:=11) (e:=2511) (x:=48730) (z:=199480) pow200881at2511 (by decide +kernel)
private lemma pow200881at6277 : (11 : ZMod 200881)^6277 = 45662 :=
  bit_odd (p:=200881) (g:=11) (e:=3138) (x:=18212) (z:=45662) pow200881at3138 (by decide +kernel)
private lemma pow200881at6480 : (11 : ZMod 200881)^6480 = 194530 :=
  bit_even (p:=200881) (g:=11) (e:=3240) (x:=29686) (z:=194530) pow200881at3240 (by decide +kernel)
private lemma pow200881at8370 : (11 : ZMod 200881)^8370 = 172962 :=
  bit_even (p:=200881) (g:=11) (e:=4185) (x:=150126) (z:=172962) pow200881at4185 (by decide +kernel)
private lemma pow200881at10044 : (11 : ZMod 200881)^10044 = 154872 :=
  bit_even (p:=200881) (g:=11) (e:=5022) (x:=199480) (z:=154872) pow200881at5022 (by decide +kernel)
private lemma pow200881at12555 : (11 : ZMod 200881)^12555 = 14271 :=
  bit_odd (p:=200881) (g:=11) (e:=6277) (x:=45662) (z:=14271) pow200881at6277 (by decide +kernel)
private lemma pow200881at16740 : (11 : ZMod 200881)^16740 = 52281 :=
  bit_even (p:=200881) (g:=11) (e:=8370) (x:=172962) (z:=52281) pow200881at8370 (by decide +kernel)
private lemma pow200881at20088 : (11 : ZMod 200881)^20088 = 144984 :=
  bit_even (p:=200881) (g:=11) (e:=10044) (x:=154872) (z:=144984) pow200881at10044 (by decide +kernel)
private lemma pow200881at25110 : (11 : ZMod 200881)^25110 = 168988 :=
  bit_even (p:=200881) (g:=11) (e:=12555) (x:=14271) (z:=168988) pow200881at12555 (by decide +kernel)
private lemma pow200881at33480 : (11 : ZMod 200881)^33480 = 116075 :=
  bit_even (p:=200881) (g:=11) (e:=16740) (x:=52281) (z:=116075) pow200881at16740 (by decide +kernel)
private lemma pow200881at40176 : (11 : ZMod 200881)^40176 = 172416 :=
  bit_even (p:=200881) (g:=11) (e:=20088) (x:=144984) (z:=172416) pow200881at20088 (by decide +kernel)
private lemma pow200881at50220 : (11 : ZMod 200881)^50220 = 102946 :=
  bit_even (p:=200881) (g:=11) (e:=25110) (x:=168988) (z:=102946) pow200881at25110 (by decide +kernel)
private lemma pow200881at66960 : (11 : ZMod 200881)^66960 = 116074 :=
  bit_even (p:=200881) (g:=11) (e:=33480) (x:=116075) (z:=116074) pow200881at33480 (by decide +kernel)
private lemma pow200881at100440 : (11 : ZMod 200881)^100440 = 200880 :=
  bit_even (p:=200881) (g:=11) (e:=50220) (x:=102946) (z:=200880) pow200881at50220 (by decide +kernel)
private lemma pow200881at200880 : (11 : ZMod 200881)^200880 = 1 :=
  bit_even (p:=200881) (g:=11) (e:=100440) (x:=200880) (z:=1) pow200881at100440 (by decide +kernel)

private theorem prime200881 : Nat.Prime 200881 := by
  refine lucas_primality 200881 ((11:ℕ):ZMod 200881) pow200881at200880 (fun q hq hd => ?_)
  have e : 200881-1 = ([2^4, 3^4, 5^1, 31^1] : List ℕ).prod := by decide +kernel
  rw [e] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11:ZMod 200881)^100440 ≠ 1
    rw [pow200881at100440]
    decide +kernel
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11:ZMod 200881)^66960 ≠ 1
    rw [pow200881at66960]
    decide +kernel
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11:ZMod 200881)^40176 ≠ 1
    rw [pow200881at40176]
    decide +kernel
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 31)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11:ZMod 200881)^6480 ≠ 1
    rw [pow200881at6480]
    decide +kernel

private lemma pow2085144781at1 : (10 : ZMod 2085144781)^1 = 10 := by simp
private lemma pow2085144781at2 : (10 : ZMod 2085144781)^2 = 100 :=
  bit_even (p:=2085144781) (g:=10) (e:=1) (x:=10) (z:=100) pow2085144781at1 (by decide +kernel)
private lemma pow2085144781at3 : (10 : ZMod 2085144781)^3 = 1000 :=
  bit_odd (p:=2085144781) (g:=10) (e:=1) (x:=10) (z:=1000) pow2085144781at1 (by decide +kernel)
private lemma pow2085144781at5 : (10 : ZMod 2085144781)^5 = 100000 :=
  bit_odd (p:=2085144781) (g:=10) (e:=2) (x:=100) (z:=100000) pow2085144781at2 (by decide +kernel)
private lemma pow2085144781at6 : (10 : ZMod 2085144781)^6 = 1000000 :=
  bit_even (p:=2085144781) (g:=10) (e:=3) (x:=1000) (z:=1000000) pow2085144781at3 (by decide +kernel)
private lemma pow2085144781at7 : (10 : ZMod 2085144781)^7 = 10000000 :=
  bit_odd (p:=2085144781) (g:=10) (e:=3) (x:=1000) (z:=10000000) pow2085144781at3 (by decide +kernel)
private lemma pow2085144781at10 : (10 : ZMod 2085144781)^10 = 1659420876 :=
  bit_even (p:=2085144781) (g:=10) (e:=5) (x:=100000) (z:=1659420876) pow2085144781at5 (by decide +kernel)
private lemma pow2085144781at11 : (10 : ZMod 2085144781)^11 = 1998195293 :=
  bit_odd (p:=2085144781) (g:=10) (e:=5) (x:=100000) (z:=1998195293) pow2085144781at5 (by decide +kernel)
private lemma pow2085144781at12 : (10 : ZMod 2085144781)^12 = 1215649901 :=
  bit_even (p:=2085144781) (g:=10) (e:=6) (x:=1000000) (z:=1215649901) pow2085144781at6 (by decide +kernel)
private lemma pow2085144781at15 : (10 : ZMod 2085144781)^15 = 10493677 :=
  bit_odd (p:=2085144781) (g:=10) (e:=7) (x:=10000000) (z:=10493677) pow2085144781at7 (by decide +kernel)
private lemma pow2085144781at20 : (10 : ZMod 2085144781)^20 = 539875157 :=
  bit_even (p:=2085144781) (g:=10) (e:=10) (x:=1659420876) (z:=539875157) pow2085144781at10 (by decide +kernel)
private lemma pow2085144781at22 : (10 : ZMod 2085144781)^22 = 1858896175 :=
  bit_even (p:=2085144781) (g:=10) (e:=11) (x:=1998195293) (z:=1858896175) pow2085144781at11 (by decide +kernel)
private lemma pow2085144781at24 : (10 : ZMod 2085144781)^24 = 311731991 :=
  bit_even (p:=2085144781) (g:=10) (e:=12) (x:=1215649901) (z:=311731991) pow2085144781at12 (by decide +kernel)
private lemma pow2085144781at31 : (10 : ZMod 2085144781)^31 = 1355522847 :=
  bit_odd (p:=2085144781) (g:=10) (e:=15) (x:=10493677) (z:=1355522847) pow2085144781at15 (by decide +kernel)
private lemma pow2085144781at40 : (10 : ZMod 2085144781)^40 = 739372680 :=
  bit_even (p:=2085144781) (g:=10) (e:=20) (x:=539875157) (z:=739372680) pow2085144781at20 (by decide +kernel)
private lemma pow2085144781at41 : (10 : ZMod 2085144781)^41 = 1138292457 :=
  bit_odd (p:=2085144781) (g:=10) (e:=20) (x:=539875157) (z:=1138292457) pow2085144781at20 (by decide +kernel)
private lemma pow2085144781at45 : (10 : ZMod 2085144781)^45 = 119210521 :=
  bit_odd (p:=2085144781) (g:=10) (e:=22) (x:=1858896175) (z:=119210521) pow2085144781at22 (by decide +kernel)
private lemma pow2085144781at49 : (10 : ZMod 2085144781)^49 = 1487540049 :=
  bit_odd (p:=2085144781) (g:=10) (e:=24) (x:=311731991) (z:=1487540049) pow2085144781at24 (by decide +kernel)
private lemma pow2085144781at62 : (10 : ZMod 2085144781)^62 = 936439483 :=
  bit_even (p:=2085144781) (g:=10) (e:=31) (x:=1355522847) (z:=936439483) pow2085144781at31 (by decide +kernel)
private lemma pow2085144781at81 : (10 : ZMod 2085144781)^81 = 218272047 :=
  bit_odd (p:=2085144781) (g:=10) (e:=40) (x:=739372680) (z:=218272047) pow2085144781at40 (by decide +kernel)
private lemma pow2085144781at82 : (10 : ZMod 2085144781)^82 = 97575689 :=
  bit_even (p:=2085144781) (g:=10) (e:=41) (x:=1138292457) (z:=97575689) pow2085144781at41 (by decide +kernel)
private lemma pow2085144781at91 : (10 : ZMod 2085144781)^91 = 310155598 :=
  bit_odd (p:=2085144781) (g:=10) (e:=45) (x:=119210521) (z:=310155598) pow2085144781at45 (by decide +kernel)
private lemma pow2085144781at99 : (10 : ZMod 2085144781)^99 = 774948165 :=
  bit_odd (p:=2085144781) (g:=10) (e:=49) (x:=1487540049) (z:=774948165) pow2085144781at49 (by decide +kernel)
private lemma pow2085144781at124 : (10 : ZMod 2085144781)^124 = 1634505546 :=
  bit_even (p:=2085144781) (g:=10) (e:=62) (x:=936439483) (z:=1634505546) pow2085144781at62 (by decide +kernel)
private lemma pow2085144781at162 : (10 : ZMod 2085144781)^162 = 1585228427 :=
  bit_even (p:=2085144781) (g:=10) (e:=81) (x:=218272047) (z:=1585228427) pow2085144781at81 (by decide +kernel)
private lemma pow2085144781at165 : (10 : ZMod 2085144781)^165 = 518393440 :=
  bit_odd (p:=2085144781) (g:=10) (e:=82) (x:=97575689) (z:=518393440) pow2085144781at82 (by decide +kernel)
private lemma pow2085144781at183 : (10 : ZMod 2085144781)^183 = 660338019 :=
  bit_odd (p:=2085144781) (g:=10) (e:=91) (x:=310155598) (z:=660338019) pow2085144781at91 (by decide +kernel)
private lemma pow2085144781at198 : (10 : ZMod 2085144781)^198 = 1979683634 :=
  bit_even (p:=2085144781) (g:=10) (e:=99) (x:=774948165) (z:=1979683634) pow2085144781at99 (by decide +kernel)
private lemma pow2085144781at248 : (10 : ZMod 2085144781)^248 = 218879641 :=
  bit_even (p:=2085144781) (g:=10) (e:=124) (x:=1634505546) (z:=218879641) pow2085144781at124 (by decide +kernel)
private lemma pow2085144781at324 : (10 : ZMod 2085144781)^324 = 862383257 :=
  bit_even (p:=2085144781) (g:=10) (e:=162) (x:=1585228427) (z:=862383257) pow2085144781at162 (by decide +kernel)
private lemma pow2085144781at331 : (10 : ZMod 2085144781)^331 = 1123514617 :=
  bit_odd (p:=2085144781) (g:=10) (e:=165) (x:=518393440) (z:=1123514617) pow2085144781at165 (by decide +kernel)
private lemma pow2085144781at367 : (10 : ZMod 2085144781)^367 = 1445082565 :=
  bit_odd (p:=2085144781) (g:=10) (e:=183) (x:=660338019) (z:=1445082565) pow2085144781at183 (by decide +kernel)
private lemma pow2085144781at397 : (10 : ZMod 2085144781)^397 = 1092591772 :=
  bit_odd (p:=2085144781) (g:=10) (e:=198) (x:=1979683634) (z:=1092591772) pow2085144781at198 (by decide +kernel)
private lemma pow2085144781at497 : (10 : ZMod 2085144781)^497 = 1217944979 :=
  bit_odd (p:=2085144781) (g:=10) (e:=248) (x:=218879641) (z:=1217944979) pow2085144781at248 (by decide +kernel)
private lemma pow2085144781at648 : (10 : ZMod 2085144781)^648 = 302078667 :=
  bit_even (p:=2085144781) (g:=10) (e:=324) (x:=862383257) (z:=302078667) pow2085144781at324 (by decide +kernel)
private lemma pow2085144781at662 : (10 : ZMod 2085144781)^662 = 1839481371 :=
  bit_even (p:=2085144781) (g:=10) (e:=331) (x:=1123514617) (z:=1839481371) pow2085144781at331 (by decide +kernel)
private lemma pow2085144781at735 : (10 : ZMod 2085144781)^735 = 419567230 :=
  bit_odd (p:=2085144781) (g:=10) (e:=367) (x:=1445082565) (z:=419567230) pow2085144781at367 (by decide +kernel)
private lemma pow2085144781at795 : (10 : ZMod 2085144781)^795 = 970310781 :=
  bit_odd (p:=2085144781) (g:=10) (e:=397) (x:=1092591772) (z:=970310781) pow2085144781at397 (by decide +kernel)
private lemma pow2085144781at994 : (10 : ZMod 2085144781)^994 = 719898221 :=
  bit_even (p:=2085144781) (g:=10) (e:=497) (x:=1217944979) (z:=719898221) pow2085144781at497 (by decide +kernel)
private lemma pow2085144781at1297 : (10 : ZMod 2085144781)^1297 = 1711265024 :=
  bit_odd (p:=2085144781) (g:=10) (e:=648) (x:=302078667) (z:=1711265024) pow2085144781at648 (by decide +kernel)
private lemma pow2085144781at1325 : (10 : ZMod 2085144781)^1325 = 558494886 :=
  bit_odd (p:=2085144781) (g:=10) (e:=662) (x:=1839481371) (z:=558494886) pow2085144781at662 (by decide +kernel)
private lemma pow2085144781at1471 : (10 : ZMod 2085144781)^1471 = 701336414 :=
  bit_odd (p:=2085144781) (g:=10) (e:=735) (x:=419567230) (z:=701336414) pow2085144781at735 (by decide +kernel)
private lemma pow2085144781at1590 : (10 : ZMod 2085144781)^1590 = 1272411578 :=
  bit_even (p:=2085144781) (g:=10) (e:=795) (x:=970310781) (z:=1272411578) pow2085144781at795 (by decide +kernel)
private lemma pow2085144781at1988 : (10 : ZMod 2085144781)^1988 = 516269415 :=
  bit_even (p:=2085144781) (g:=10) (e:=994) (x:=719898221) (z:=516269415) pow2085144781at994 (by decide +kernel)
private lemma pow2085144781at2595 : (10 : ZMod 2085144781)^2595 = 93294802 :=
  bit_odd (p:=2085144781) (g:=10) (e:=1297) (x:=1711265024) (z:=93294802) pow2085144781at1297 (by decide +kernel)
private lemma pow2085144781at2651 : (10 : ZMod 2085144781)^2651 = 1331266136 :=
  bit_odd (p:=2085144781) (g:=10) (e:=1325) (x:=558494886) (z:=1331266136) pow2085144781at1325 (by decide +kernel)
private lemma pow2085144781at2942 : (10 : ZMod 2085144781)^2942 = 44370757 :=
  bit_even (p:=2085144781) (g:=10) (e:=1471) (x:=701336414) (z:=44370757) pow2085144781at1471 (by decide +kernel)
private lemma pow2085144781at3181 : (10 : ZMod 2085144781)^3181 = 1360318145 :=
  bit_odd (p:=2085144781) (g:=10) (e:=1590) (x:=1272411578) (z:=1360318145) pow2085144781at1590 (by decide +kernel)
private lemma pow2085144781at3977 : (10 : ZMod 2085144781)^3977 = 1519913322 :=
  bit_odd (p:=2085144781) (g:=10) (e:=1988) (x:=516269415) (z:=1519913322) pow2085144781at1988 (by decide +kernel)
private lemma pow2085144781at5190 : (10 : ZMod 2085144781)^5190 = 307840392 :=
  bit_even (p:=2085144781) (g:=10) (e:=2595) (x:=93294802) (z:=307840392) pow2085144781at2595 (by decide +kernel)
private lemma pow2085144781at5302 : (10 : ZMod 2085144781)^5302 = 959615832 :=
  bit_even (p:=2085144781) (g:=10) (e:=2651) (x:=1331266136) (z:=959615832) pow2085144781at2651 (by decide +kernel)
private lemma pow2085144781at5885 : (10 : ZMod 2085144781)^5885 = 1921032173 :=
  bit_odd (p:=2085144781) (g:=10) (e:=2942) (x:=44370757) (z:=1921032173) pow2085144781at2942 (by decide +kernel)
private lemma pow2085144781at6363 : (10 : ZMod 2085144781)^6363 = 280161991 :=
  bit_odd (p:=2085144781) (g:=10) (e:=3181) (x:=1360318145) (z:=280161991) pow2085144781at3181 (by decide +kernel)
private lemma pow2085144781at7954 : (10 : ZMod 2085144781)^7954 = 1608644017 :=
  bit_even (p:=2085144781) (g:=10) (e:=3977) (x:=1519913322) (z:=1608644017) pow2085144781at3977 (by decide +kernel)
private lemma pow2085144781at10380 : (10 : ZMod 2085144781)^10380 = 1066640482 :=
  bit_even (p:=2085144781) (g:=10) (e:=5190) (x:=307840392) (z:=1066640482) pow2085144781at5190 (by decide +kernel)
private lemma pow2085144781at10605 : (10 : ZMod 2085144781)^10605 = 1356855275 :=
  bit_odd (p:=2085144781) (g:=10) (e:=5302) (x:=959615832) (z:=1356855275) pow2085144781at5302 (by decide +kernel)
private lemma pow2085144781at11770 : (10 : ZMod 2085144781)^11770 = 388613560 :=
  bit_even (p:=2085144781) (g:=10) (e:=5885) (x:=1921032173) (z:=388613560) pow2085144781at5885 (by decide +kernel)
private lemma pow2085144781at12726 : (10 : ZMod 2085144781)^12726 = 1110237756 :=
  bit_even (p:=2085144781) (g:=10) (e:=6363) (x:=280161991) (z:=1110237756) pow2085144781at6363 (by decide +kernel)
private lemma pow2085144781at15908 : (10 : ZMod 2085144781)^15908 = 1116052727 :=
  bit_even (p:=2085144781) (g:=10) (e:=7954) (x:=1608644017) (z:=1116052727) pow2085144781at7954 (by decide +kernel)
private lemma pow2085144781at21211 : (10 : ZMod 2085144781)^21211 = 335370363 :=
  bit_odd (p:=2085144781) (g:=10) (e:=10605) (x:=1356855275) (z:=335370363) pow2085144781at10605 (by decide +kernel)
private lemma pow2085144781at23540 : (10 : ZMod 2085144781)^23540 = 1542076816 :=
  bit_even (p:=2085144781) (g:=10) (e:=11770) (x:=388613560) (z:=1542076816) pow2085144781at11770 (by decide +kernel)
private lemma pow2085144781at25453 : (10 : ZMod 2085144781)^25453 = 135483217 :=
  bit_odd (p:=2085144781) (g:=10) (e:=12726) (x:=1110237756) (z:=135483217) pow2085144781at12726 (by decide +kernel)
private lemma pow2085144781at31816 : (10 : ZMod 2085144781)^31816 = 2029154397 :=
  bit_even (p:=2085144781) (g:=10) (e:=15908) (x:=1116052727) (z:=2029154397) pow2085144781at15908 (by decide +kernel)
private lemma pow2085144781at42422 : (10 : ZMod 2085144781)^42422 = 1647086556 :=
  bit_even (p:=2085144781) (g:=10) (e:=21211) (x:=335370363) (z:=1647086556) pow2085144781at21211 (by decide +kernel)
private lemma pow2085144781at47081 : (10 : ZMod 2085144781)^47081 = 1730025674 :=
  bit_odd (p:=2085144781) (g:=10) (e:=23540) (x:=1542076816) (z:=1730025674) pow2085144781at23540 (by decide +kernel)
private lemma pow2085144781at50906 : (10 : ZMod 2085144781)^50906 = 1599654047 :=
  bit_even (p:=2085144781) (g:=10) (e:=25453) (x:=135483217) (z:=1599654047) pow2085144781at25453 (by decide +kernel)
private lemma pow2085144781at63633 : (10 : ZMod 2085144781)^63633 = 856332762 :=
  bit_odd (p:=2085144781) (g:=10) (e:=31816) (x:=2029154397) (z:=856332762) pow2085144781at31816 (by decide +kernel)
private lemma pow2085144781at84844 : (10 : ZMod 2085144781)^84844 = 1714949521 :=
  bit_even (p:=2085144781) (g:=10) (e:=42422) (x:=1647086556) (z:=1714949521) pow2085144781at42422 (by decide +kernel)
private lemma pow2085144781at94162 : (10 : ZMod 2085144781)^94162 = 865004858 :=
  bit_even (p:=2085144781) (g:=10) (e:=47081) (x:=1730025674) (z:=865004858) pow2085144781at47081 (by decide +kernel)
private lemma pow2085144781at101813 : (10 : ZMod 2085144781)^101813 = 160602629 :=
  bit_odd (p:=2085144781) (g:=10) (e:=50906) (x:=1599654047) (z:=160602629) pow2085144781at50906 (by decide +kernel)
private lemma pow2085144781at127267 : (10 : ZMod 2085144781)^127267 = 498613812 :=
  bit_odd (p:=2085144781) (g:=10) (e:=63633) (x:=856332762) (z:=498613812) pow2085144781at63633 (by decide +kernel)
private lemma pow2085144781at169689 : (10 : ZMod 2085144781)^169689 = 1525569663 :=
  bit_odd (p:=2085144781) (g:=10) (e:=84844) (x:=1714949521) (z:=1525569663) pow2085144781at84844 (by decide +kernel)
private lemma pow2085144781at188325 : (10 : ZMod 2085144781)^188325 = 635130295 :=
  bit_odd (p:=2085144781) (g:=10) (e:=94162) (x:=865004858) (z:=635130295) pow2085144781at94162 (by decide +kernel)
private lemma pow2085144781at203627 : (10 : ZMod 2085144781)^203627 = 1992897866 :=
  bit_odd (p:=2085144781) (g:=10) (e:=101813) (x:=160602629) (z:=1992897866) pow2085144781at101813 (by decide +kernel)
private lemma pow2085144781at254534 : (10 : ZMod 2085144781)^254534 = 1206353064 :=
  bit_even (p:=2085144781) (g:=10) (e:=127267) (x:=498613812) (z:=1206353064) pow2085144781at127267 (by decide +kernel)
private lemma pow2085144781at339379 : (10 : ZMod 2085144781)^339379 = 544205612 :=
  bit_odd (p:=2085144781) (g:=10) (e:=169689) (x:=1525569663) (z:=544205612) pow2085144781at169689 (by decide +kernel)
private lemma pow2085144781at376651 : (10 : ZMod 2085144781)^376651 = 1583626029 :=
  bit_odd (p:=2085144781) (g:=10) (e:=188325) (x:=635130295) (z:=1583626029) pow2085144781at188325 (by decide +kernel)
private lemma pow2085144781at407254 : (10 : ZMod 2085144781)^407254 = 794597977 :=
  bit_even (p:=2085144781) (g:=10) (e:=203627) (x:=1992897866) (z:=794597977) pow2085144781at203627 (by decide +kernel)
private lemma pow2085144781at509068 : (10 : ZMod 2085144781)^509068 = 1162157941 :=
  bit_even (p:=2085144781) (g:=10) (e:=254534) (x:=1206353064) (z:=1162157941) pow2085144781at254534 (by decide +kernel)
private lemma pow2085144781at678758 : (10 : ZMod 2085144781)^678758 = 2041316183 :=
  bit_even (p:=2085144781) (g:=10) (e:=339379) (x:=544205612) (z:=2041316183) pow2085144781at339379 (by decide +kernel)
private lemma pow2085144781at753303 : (10 : ZMod 2085144781)^753303 = 334223009 :=
  bit_odd (p:=2085144781) (g:=10) (e:=376651) (x:=1583626029) (z:=334223009) pow2085144781at376651 (by decide +kernel)
private lemma pow2085144781at814509 : (10 : ZMod 2085144781)^814509 = 1326476962 :=
  bit_odd (p:=2085144781) (g:=10) (e:=407254) (x:=794597977) (z:=1326476962) pow2085144781at407254 (by decide +kernel)
private lemma pow2085144781at1018137 : (10 : ZMod 2085144781)^1018137 = 1978268048 :=
  bit_odd (p:=2085144781) (g:=10) (e:=509068) (x:=1162157941) (z:=1978268048) pow2085144781at509068 (by decide +kernel)
private lemma pow2085144781at1357516 : (10 : ZMod 2085144781)^1357516 = 117715011 :=
  bit_even (p:=2085144781) (g:=10) (e:=678758) (x:=2041316183) (z:=117715011) pow2085144781at678758 (by decide +kernel)
private lemma pow2085144781at1506607 : (10 : ZMod 2085144781)^1506607 = 970396320 :=
  bit_odd (p:=2085144781) (g:=10) (e:=753303) (x:=334223009) (z:=970396320) pow2085144781at753303 (by decide +kernel)
private lemma pow2085144781at1629019 : (10 : ZMod 2085144781)^1629019 = 992079591 :=
  bit_odd (p:=2085144781) (g:=10) (e:=814509) (x:=1326476962) (z:=992079591) pow2085144781at814509 (by decide +kernel)
private lemma pow2085144781at2036274 : (10 : ZMod 2085144781)^2036274 = 261667627 :=
  bit_even (p:=2085144781) (g:=10) (e:=1018137) (x:=1978268048) (z:=261667627) pow2085144781at1018137 (by decide +kernel)
private lemma pow2085144781at2715032 : (10 : ZMod 2085144781)^2715032 = 428028964 :=
  bit_even (p:=2085144781) (g:=10) (e:=1357516) (x:=117715011) (z:=428028964) pow2085144781at1357516 (by decide +kernel)
private lemma pow2085144781at3013215 : (10 : ZMod 2085144781)^3013215 = 749860487 :=
  bit_odd (p:=2085144781) (g:=10) (e:=1506607) (x:=970396320) (z:=749860487) pow2085144781at1506607 (by decide +kernel)
private lemma pow2085144781at3258038 : (10 : ZMod 2085144781)^3258038 = 1160318838 :=
  bit_even (p:=2085144781) (g:=10) (e:=1629019) (x:=992079591) (z:=1160318838) pow2085144781at1629019 (by decide +kernel)
private lemma pow2085144781at4072548 : (10 : ZMod 2085144781)^4072548 = 1972928947 :=
  bit_even (p:=2085144781) (g:=10) (e:=2036274) (x:=261667627) (z:=1972928947) pow2085144781at2036274 (by decide +kernel)
private lemma pow2085144781at5430064 : (10 : ZMod 2085144781)^5430064 = 2055755533 :=
  bit_even (p:=2085144781) (g:=10) (e:=2715032) (x:=428028964) (z:=2055755533) pow2085144781at2715032 (by decide +kernel)
private lemma pow2085144781at6026430 : (10 : ZMod 2085144781)^6026430 = 1187916222 :=
  bit_even (p:=2085144781) (g:=10) (e:=3013215) (x:=749860487) (z:=1187916222) pow2085144781at3013215 (by decide +kernel)
private lemma pow2085144781at6516077 : (10 : ZMod 2085144781)^6516077 = 1439393102 :=
  bit_odd (p:=2085144781) (g:=10) (e:=3258038) (x:=1160318838) (z:=1439393102) pow2085144781at3258038 (by decide +kernel)
private lemma pow2085144781at8145096 : (10 : ZMod 2085144781)^8145096 = 1808812799 :=
  bit_even (p:=2085144781) (g:=10) (e:=4072548) (x:=1972928947) (z:=1808812799) pow2085144781at4072548 (by decide +kernel)
private lemma pow2085144781at10860129 : (10 : ZMod 2085144781)^10860129 = 434876988 :=
  bit_odd (p:=2085144781) (g:=10) (e:=5430064) (x:=2055755533) (z:=434876988) pow2085144781at5430064 (by decide +kernel)
private lemma pow2085144781at12052860 : (10 : ZMod 2085144781)^12052860 = 1861866849 :=
  bit_even (p:=2085144781) (g:=10) (e:=6026430) (x:=1187916222) (z:=1861866849) pow2085144781at6026430 (by decide +kernel)
private lemma pow2085144781at13032154 : (10 : ZMod 2085144781)^13032154 = 1948151716 :=
  bit_even (p:=2085144781) (g:=10) (e:=6516077) (x:=1439393102) (z:=1948151716) pow2085144781at6516077 (by decide +kernel)
private lemma pow2085144781at16290193 : (10 : ZMod 2085144781)^16290193 = 1707428967 :=
  bit_odd (p:=2085144781) (g:=10) (e:=8145096) (x:=1808812799) (z:=1707428967) pow2085144781at8145096 (by decide +kernel)
private lemma pow2085144781at21720258 : (10 : ZMod 2085144781)^21720258 = 417245088 :=
  bit_even (p:=2085144781) (g:=10) (e:=10860129) (x:=434876988) (z:=417245088) pow2085144781at10860129 (by decide +kernel)
private lemma pow2085144781at26064309 : (10 : ZMod 2085144781)^26064309 = 952734049 :=
  bit_odd (p:=2085144781) (g:=10) (e:=13032154) (x:=1948151716) (z:=952734049) pow2085144781at13032154 (by decide +kernel)
private lemma pow2085144781at32580387 : (10 : ZMod 2085144781)^32580387 = 2011133531 :=
  bit_odd (p:=2085144781) (g:=10) (e:=16290193) (x:=1707428967) (z:=2011133531) pow2085144781at16290193 (by decide +kernel)
private lemma pow2085144781at43440516 : (10 : ZMod 2085144781)^43440516 = 756363998 :=
  bit_even (p:=2085144781) (g:=10) (e:=21720258) (x:=417245088) (z:=756363998) pow2085144781at21720258 (by decide +kernel)
private lemma pow2085144781at52128619 : (10 : ZMod 2085144781)^52128619 = 1323502156 :=
  bit_odd (p:=2085144781) (g:=10) (e:=26064309) (x:=952734049) (z:=1323502156) pow2085144781at26064309 (by decide +kernel)
private lemma pow2085144781at65160774 : (10 : ZMod 2085144781)^65160774 = 212599405 :=
  bit_even (p:=2085144781) (g:=10) (e:=32580387) (x:=2011133531) (z:=212599405) pow2085144781at32580387 (by decide +kernel)
private lemma pow2085144781at86881032 : (10 : ZMod 2085144781)^86881032 = 1241687463 :=
  bit_even (p:=2085144781) (g:=10) (e:=43440516) (x:=756363998) (z:=1241687463) pow2085144781at43440516 (by decide +kernel)
private lemma pow2085144781at104257239 : (10 : ZMod 2085144781)^104257239 = 1603965233 :=
  bit_odd (p:=2085144781) (g:=10) (e:=52128619) (x:=1323502156) (z:=1603965233) pow2085144781at52128619 (by decide +kernel)
private lemma pow2085144781at130321548 : (10 : ZMod 2085144781)^130321548 = 1695418290 :=
  bit_even (p:=2085144781) (g:=10) (e:=65160774) (x:=212599405) (z:=1695418290) pow2085144781at65160774 (by decide +kernel)
private lemma pow2085144781at173762065 : (10 : ZMod 2085144781)^173762065 = 735812640 :=
  bit_odd (p:=2085144781) (g:=10) (e:=86881032) (x:=1241687463) (z:=735812640) pow2085144781at86881032 (by decide +kernel)
private lemma pow2085144781at208514478 : (10 : ZMod 2085144781)^208514478 = 306193749 :=
  bit_even (p:=2085144781) (g:=10) (e:=104257239) (x:=1603965233) (z:=306193749) pow2085144781at104257239 (by decide +kernel)
private lemma pow2085144781at260643097 : (10 : ZMod 2085144781)^260643097 = 679118649 :=
  bit_odd (p:=2085144781) (g:=10) (e:=130321548) (x:=1695418290) (z:=679118649) pow2085144781at130321548 (by decide +kernel)
private lemma pow2085144781at347524130 : (10 : ZMod 2085144781)^347524130 = 526251774 :=
  bit_even (p:=2085144781) (g:=10) (e:=173762065) (x:=735812640) (z:=526251774) pow2085144781at173762065 (by decide +kernel)
private lemma pow2085144781at417028956 : (10 : ZMod 2085144781)^417028956 = 1091487843 :=
  bit_even (p:=2085144781) (g:=10) (e:=208514478) (x:=306193749) (z:=1091487843) pow2085144781at208514478 (by decide +kernel)
private lemma pow2085144781at521286195 : (10 : ZMod 2085144781)^521286195 = 1048907311 :=
  bit_odd (p:=2085144781) (g:=10) (e:=260643097) (x:=679118649) (z:=1048907311) pow2085144781at260643097 (by decide +kernel)
private lemma pow2085144781at695048260 : (10 : ZMod 2085144781)^695048260 = 526251773 :=
  bit_even (p:=2085144781) (g:=10) (e:=347524130) (x:=526251774) (z:=526251773) pow2085144781at347524130 (by decide +kernel)
private lemma pow2085144781at1042572390 : (10 : ZMod 2085144781)^1042572390 = 2085144780 :=
  bit_even (p:=2085144781) (g:=10) (e:=521286195) (x:=1048907311) (z:=2085144780) pow2085144781at521286195 (by decide +kernel)
private lemma pow2085144781at2085144780 : (10 : ZMod 2085144781)^2085144780 = 1 :=
  bit_even (p:=2085144781) (g:=10) (e:=1042572390) (x:=2085144780) (z:=1) pow2085144781at1042572390 (by decide +kernel)

private theorem prime2085144781 : Nat.Prime 2085144781 := by
  refine lucas_primality 2085144781 ((10:ℕ):ZMod 2085144781) pow2085144781at2085144780 (fun q hq hd => ?_)
  have e : 2085144781-1 = ([2^2, 3^1, 5^1, 173^1, 200881^1] : List ℕ).prod := by decide +kernel
  rw [e] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (10:ZMod 2085144781)^1042572390 ≠ 1
    rw [pow2085144781at1042572390]
    decide +kernel
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (10:ZMod 2085144781)^695048260 ≠ 1
    rw [pow2085144781at695048260]
    decide +kernel
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (10:ZMod 2085144781)^417028956 ≠ 1
    rw [pow2085144781at417028956]
    decide +kernel
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 173)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (10:ZMod 2085144781)^12052860 ≠ 1
    rw [pow2085144781at12052860]
    decide +kernel
  · have eq := (Nat.prime_dvd_prime_iff_eq hq prime200881).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (10:ZMod 2085144781)^10380 ≠ 1
    rw [pow2085144781at10380]
    decide +kernel

theorem witness2085144781 : Erdos382.LargestPrimeRepeated 4347828757731537944 4347828757731537962 := by
  apply from_square (p := 2085144781) (by decide) (by decide) prime2085144781 (by decide)
  intro n hn q hq hd
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hn
  interval_cases n
  · exact bounded_factors hq hd [2, 2, 2, 28627, 465587, 40776107] (by norm_num) (by decide)
  · exact bounded_factors hq hd [3, 3, 5, 31, 43, 89, 60539, 13452547] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2, 7, 487, 5131249, 124277453] (by norm_num) (by decide)
  · exact bounded_factors hq hd [11, 243390841, 1623960697] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2, 2, 3, 23, 677, 554137, 41991127] (by norm_num) (by decide)
  · exact bounded_factors hq hd [13, 48193, 158699, 43729139] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2, 5, 5, 827, 977, 1223, 2269, 38783] (by norm_num) (by decide)
  · exact bounded_factors hq hd [3, 1249, 2596871, 446825923] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2, 2, 2, 2, 2, 19, 130321549, 54872231] (by norm_num) (by decide)
  · exact bounded_factors hq hd [7, 281, 577, 92353, 41480239] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2, 3, 3, 3, 3, 3, 709, 86371, 146090501] (by norm_num) (by decide)
  · exact bounded_factors hq hd [5, 547, 8935391, 177910483] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2, 2, 202049, 4241101, 1268461] (by norm_num) (by decide)
  · exact bounded_factors hq hd [3, 59, 9721, 214499, 11780479] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2, 11, 3011, 12613, 29833, 174431] (by norm_num) (by decide)
  · exact bounded_factors hq hd [17, 17, 1583, 50993, 186373049] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2, 2, 2, 3, 5, 7, 173, 200881, 148938913] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2085144781, 2085144781] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2, 13, 41, 5113, 18401, 43350889] (by norm_num) (by decide)


private lemma unique_large (n p y : ℕ) (hn : 0 < n) (hn' : n ≤ y^2)
    (hp : p.Prime) (hpy : y < p) (hpn : p ∣ n) : n.maxPrimeFac = p := by
  have hle := Nat.le_maxPrimeFac hn.ne' hp hpn
  by_contra he
  have hq := Nat.prime_maxPrimeFac_of_one_lt n ((hp.one_lt).trans_le (Nat.le_of_dvd hn hpn))
  have hcop := (Nat.coprime_primes hp hq).mpr (Ne.symm he)
  have hd := hcop.mul_dvd_of_dvd_of_dvd hpn (Nat.maxPrimeFac_dvd (n:=n))
  have big : y*y < p*n.maxPrimeFac := Nat.mul_lt_mul_of_lt_of_lt hpy (hpy.trans_le hle)
  have small := Nat.le_of_dvd hn hd
  nlinarith

private lemma large_to_rough (a y : ℕ) (hb : a+y ≤ y^2) :
    (((a+y).choose y).primeFactors.filter fun p => y < p).card ≤ ((Finset.Icc (a+1) (a+y)).filter fun n : ℕ => y < n.maxPrimeFac).card := by
  let B := (a+y).choose y
  have hdiv : B ∣ ∏ i ∈ range y, (a+1+i) := by
    rw [← Nat.ascFactorial_eq_prod_range, Nat.ascFactorial_eq_factorial_mul_choose]
    exact dvd_mul_left _ _
  have subs : (B.primeFactors.filter fun p => y<p) ⊆ ((Finset.Icc (a+1) (a+y)).filter fun n : ℕ => y < n.maxPrimeFac).image Nat.maxPrimeFac := by
    intro p hp
    obtain ⟨hf,hy⟩ := mem_filter.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hf
    have hpb := Nat.dvd_of_mem_primeFactors hf
    obtain ⟨i,hi,hd⟩ := (Prime.dvd_finsetProd_iff hpr.prime _).mp (hpb.trans hdiv)
    have hii := mem_range.mp hi
    have he := unique_large (a+1+i) p y (by omega) (by omega) hpr hy hd
    exact mem_image.mpr ⟨a+1+i, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩, he ▸ hy⟩, he⟩
  exact (card_le_card subs).trans card_image_le

/-- With B the binomial coefficient of the block, y^y ≤ 2^y B. -/
private lemma mass (a y : ℕ) (hy : 0<y) (ha : y^2 ≤ 2*(a+1)) :
    y^y ≤ 2^y*(a+y).choose y := by
  let B := (a+y).choose y
  have h := Nat.pow_succ_le_ascFactorial (a+1) y
  rw [Nat.ascFactorial_eq_factorial_mul_choose] at h
  have hh : (a+1)^y ≤ y^y*B := h.trans (Nat.mul_le_mul_right _ (Nat.factorial_le_pow y))
  have e : y^y*y^y ≤ y^y*(2^y*B) := by
    calc y^y*y^y = (y^2)^y := by rw [pow_two y,mul_pow]
         _ ≤ (2*(a+1))^y := Nat.pow_le_pow_left ha y
         _ = 2^y*(a+1)^y := mul_pow .. 
         _ ≤ 2^y*(y^y*B) := Nat.mul_le_mul_left _ hh
         _ = y^y*(2^y*B) := by ring
  exact Nat.le_of_mul_le_mul_left e (by positivity)

private lemma full_mass (a y : ℕ) (hy : 0<y) (ha : y^2 ≤ 2*(a+1)) (hb : a+y ≤ y^2) :
    y^y ≤ 2^y*(y^2)^(((Finset.Icc (a+1) (a+y)).filter fun n : ℕ => y < n.maxPrimeFac).card + Nat.primeCounting y) := by
  let B := (a+y).choose y
  let S := B.primeFactors
  have hB : 0<B := Nat.choose_pos (by omega : y ≤ a+y)
  have hupper : B ≤ (y^2)^S.card := by
    calc B = ∏ p ∈ S, p^B.factorization p := Nat.prod_primeFactors_pow_factorization hB.ne'
         _ ≤ ∏ _p ∈ S, y^2 := by
           apply Finset.prod_le_prod'
           intro p _
           exact (Nat.pow_factorization_choose_le (by omega : 0<a+y)).trans hb
         _ = (y^2)^S.card := by simp
  have hg : (S.filter fun p => y<p).card ≤ ((Finset.Icc (a+1) (a+y)).filter fun n : ℕ => y < n.maxPrimeFac).card := large_to_rough a y hb
  have hs : (S.filter fun p => p≤y).card ≤ Nat.primeCounting y := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply card_le_card
    intro p hp
    obtain ⟨h,hp⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨hp,Nat.prime_of_mem_primeFactors h⟩
  have eq : (S.filter fun p => p≤y).card + (S.filter fun p => y<p).card = S.card := by
    simpa [not_le] using (card_filter_add_card_filter_not (p:=fun p => p≤y) (s:=S))
  apply (mass a y hy ha).trans
  exact Nat.mul_le_mul_left _ (hupper.trans (Nat.pow_le_pow_right (by positivity) (by omega)))

open Filter Real

/-- Uniform in all admissible blocks, the deficit of twice the rough count
from y is at most a constant times y/log y. -/
theorem deficit : ∀ᶠ y : ℕ in atTop, ∀ a : ℕ, y^2 ≤ 2*(a+1) → a+y ≤ y^2 →
    ((y:ℝ)-2*(((Finset.Icc (a+1) (a+y)).filter fun n : ℕ => y < n.maxPrimeFac).card:ℝ))*log y ≤ (log 2+2*(log 4+1))*(y:ℝ) := by
  have pc := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1))
  filter_upwards [pc,eventually_ge_atTop (2:ℕ)] with y hpi hy
  intro a ha hb
  have hyR : (1:ℝ)<y := by exact_mod_cast (by omega : 1<y)
  have lpos := Real.log_pos hyR
  have pi_bound : (Nat.primeCounting y:ℝ)*log y ≤ (log 4+1)*y := by
    apply (le_div_iff₀ lpos).mp
    simpa using hpi
  have hm : (y:ℝ)^y ≤ (2:ℝ)^y*((y:ℝ)^2)^(((Finset.Icc (a+1) (a+y)).filter fun n : ℕ => y < n.maxPrimeFac).card+Nat.primeCounting y) := by
    exact_mod_cast full_mass a y (by omega) ha hb
  have l := Real.log_le_log (by positivity) hm
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow] at l
  push_cast at l
  linarith only [l,pi_bound]

/-- For each ε>0, each sufficiently high block of length y in the upper
half of [1,y²] has rough proportion at least 1/2−ε. -/
theorem near_half (ε : ℝ) (hε : 0<ε) : ∀ᶠ y : ℕ in atTop,
    ∀ a : ℕ, y^2 ≤ 2*(a+1) → a+y ≤ y^2 →
      (1/2-ε)*(y:ℝ) ≤ (((Finset.Icc (a+1) (a+y)).filter fun n : ℕ => y < n.maxPrimeFac).card:ℝ) := by
  let C : ℝ := log 2+2*(log 4+1)
  have grow := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop (C/(2*ε)))
  filter_upwards [deficit,grow,eventually_ge_atTop (2:ℕ)] with y h hg hy
  intro a ha hb
  change C/(2*ε) ≤ log y at hg
  have hc := (div_le_iff₀ (by positivity : 0<2*ε)).mp hg
  have h' := h a ha hb
  change _ ≤ C*(y:ℝ) at h'
  have h'' := mul_le_mul_of_nonneg_right hc (by positivity : 0≤(y:ℝ))
  have hy' : (1:ℝ)<y := by exact_mod_cast (by omega : 1<y)
  have step : ((y:ℝ)-2*(((Finset.Icc (a+1) (a+y)).filter fun n : ℕ => y < n.maxPrimeFac).card:ℝ))*log y ≤ (2*ε*(y:ℝ))*log y :=
    h'.trans (by linarith only [h''])
  have result := (mul_le_mul_iff_left₀ (Real.log_pos hy')).mp step
  linarith


private lemma repeated_at_square (k y n : ℕ) (hn : 2 ≤ n) (hp : y < n.maxPrimeFac)
    (hs : ∀ j ∈ Finset.Icc 1 k, (n ^ 2 + j).maxPrimeFac ≤ y) :
    Erdos382.LargestPrimeRepeated (n ^ 2) (n ^ 2 + k) := by
  let I := Finset.Icc (n ^ 2) (n ^ 2 + k)
  let P := ∏ m ∈ I, m
  have hn2 : 1 < n ^ 2 := by nlinarith
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m hm => by
    have := (Finset.mem_Icc.mp hm).1
    omega
  have hsq : n ^ 2 ∣ P := Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hP : 1 < P := lt_of_lt_of_le hn2 (Nat.le_of_dvd (Nat.pos_of_ne_zero hP0) hsq)
  have hq := Nat.prime_maxPrimeFac_of_one_lt P hP
  have hqle : P.maxPrimeFac ≤ n.maxPrimeFac := by
    obtain ⟨m, hm, hqm⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp
      (show P.maxPrimeFac ∣ ∏ m ∈ I, m from Nat.maxPrimeFac_dvd)
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
    by_cases he : m = n ^ 2
    · rw [he] at hqm
      exact Nat.le_maxPrimeFac (by omega) hq (hq.dvd_of_dvd_pow hqm)
    · have hj := hs (m - n ^ 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [Nat.add_sub_of_le hlo] at hj
      exact (Nat.le_maxPrimeFac (by omega) hq hqm).trans (hj.trans hp.le)
  have hpp := Nat.prime_maxPrimeFac_of_one_lt n (by omega)
  have hd : n.maxPrimeFac ^ 2 ∣ P := (pow_dvd_pow_of_dvd Nat.maxPrimeFac_dvd 2).trans hsq
  have he : P.maxPrimeFac = n.maxPrimeFac := Nat.maxPrimeFac_eq_of_dvd_of_le
    P _ (Nat.pos_of_ne_zero hP0) hpp ((dvd_pow_self _ two_ne_zero).trans hd) hqle
  refine ⟨by omega, by omega, by omega, ?_⟩
  change P.maxPrimeFac ^ 2 ∣ P
  rwa [he]

/-- Simultaneously smooth square shifts occur in each sufficiently high dyadic window.
This follows from the polynomial construction recorded in desk notes 482590--482597. -/
def H1 : Prop := ∀ k : ℕ, 19 ≤ k → ∀ᶠ y : ℕ in atTop,
    0 < ((Icc (y^2/2+2) (y^2)).filter fun n =>
        ∀ j ∈ Icc 1 k, (n^2+j).maxPrimeFac ≤ y).card

/-- Along arbitrarily high scales, translating the roughness test across a block
of length y increases its mean over the selected centers by at most one quarter.
This is the outstanding correlation estimate. -/
def H2 : Prop := ∀ k Y : ℕ, 19 ≤ k → ∃ y ≥ Y,
    let A := (Icc (y^2/2+2) (y^2)).filter fun n =>
      ∀ j ∈ Icc 1 k, (n^2+j).maxPrimeFac ≤ y
    let B := fun n => min n (y^2-y)
    4*(∑ n ∈ A, ((Icc (B n+1) (B n+y)).filter fun m => y < m.maxPrimeFac).card)
      ≤ y*A.card + 4*y*(A.filter fun m => y < m.maxPrimeFac).card

theorem main : H1 → H2 → OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ k _
  by_cases finite : k ≤ 18
  · exact ⟨4347828757731537944,4347828757731537962,witness2085144781,by omega⟩
  · obtain ⟨y,n,hn,hp,hs⟩ := center h₁ h₂ k (by omega)
    exact ⟨n^2,n^2+k,repeated_at_square k y n hn hp hs,by omega⟩
where
  center (h₁ : H1) (h₂ : H2) (k : ℕ) (hk : 19 ≤ k) :
      ∃ y n : ℕ, 2 ≤ n ∧ y < n.maxPrimeFac ∧
        ∀ j ∈ Icc 1 k, (n^2+j).maxPrimeFac ≤ y := by
    have roughThird := near_half (1/6) (by norm_num)
    obtain ⟨Y,hY⟩ := eventually_atTop.1 ((h₁ k hk).and (roughThird.and (eventually_ge_atTop (4:ℕ))))
    obtain ⟨y,hy,hh⟩ := h₂ k Y hk
    obtain ⟨hp,hR,h4⟩ := hY y hy
    let A := (Icc (y^2/2+2) (y^2)).filter fun n =>
        ∀ j ∈ Icc 1 k, (n^2+j).maxPrimeFac ≤ y
    let B := fun n => min n (y^2-y)
    let count := fun n => ((Icc (B n+1) (B n+y)).filter fun m => y < m.maxPrimeFac).card
    let good := A.filter fun m => y < m.maxPrimeFac
    change 0 < A.card at hp
    change 4*(∑ n ∈ A, count n) ≤ y*A.card + 4*y*good.card at hh
    have sq : 2*y ≤ y^2 := by nlinarith
    have sub : y^2-y+y = y^2 := by omega
    have one (n : ℕ) (hn : n ∈ A) : y ≤ 3*count n := by
      have hn' := (mem_Icc.mp (mem_filter.mp hn).1).1
      have lo : y^2 ≤ 2*(B n+1) := by dsimp [B]; omega
      have hi : B n+y ≤ y^2 := by dsimp [B]; omega
      have e := hR (B n) lo hi
      change ((1:ℝ)/2-1/6)*y ≤ (count n:ℝ) at e
      exact_mod_cast (by linarith only [e] : (y:ℝ) ≤ 3*(count n:ℝ))
    have total : y*A.card ≤ 3*(∑ n ∈ A, count n) := by
      calc y*A.card = ∑ _n ∈ A, y := by simp [mul_comm]
           _ ≤ ∑ n ∈ A, 3*count n := sum_le_sum one
           _ = 3*∑ n ∈ A, count n := (mul_sum ..).symm
    have goodpos : 0 < good.card := by
      by_contra! no
      have z : good.card = 0 := by omega
      rw [z,mul_zero,add_zero] at hh
      have pos := Nat.mul_pos (by omega : 0<y) hp
      omega
    obtain ⟨n,hn⟩ := Finset.card_pos.mp goodpos
    obtain ⟨hm,hr⟩ := mem_filter.mp hn
    obtain ⟨hn',hs⟩ := mem_filter.mp hm
    have low := (mem_Icc.mp hn').1
    exact ⟨y,n,by omega,hr,hs⟩

end OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R1_H2_R1_H2_R2
