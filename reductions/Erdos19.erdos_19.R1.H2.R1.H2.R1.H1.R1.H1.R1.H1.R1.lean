import OMAReductions.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Credit: @AmfixXx (Certyfikat)
-- Split the incidence argument into the three-point and one-point counts.
-- Fisher's bound is classical; the parent reduction by sanchan provides a formal version.
-- The general packing bound is due to Seymour, Combinatorica 2 (1982), 91-97.
namespace OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- The three high-degree points in a minimum block give a large-block pair budget.
def H1 : Prop :=
  ∀ (n r : ℕ) (K : Finset (Finset (Fin n))), 3 ≤ r → 2*r*r-r ≤ n →
    (∃ T ∈ K, T.card = r) → (∀ A ∈ K, r ≤ A.card) →
    (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
    (¬ ∃ T ⊆ K, T.card = 3 ∧ ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B) →
    2*n < K.card →
    ∃ t q u z : ℤ, 0 ≤ t ∧ 0 ≤ q ∧ 0 ≤ u ∧ 1 ≤ z ∧
      ((r : ℤ)-2)*u ≤ q ∧ t+q-u ≤ 2*z-1 ∧
      (n : ℤ) = 2*(r : ℤ)^2-r + r*t+((r : ℤ)-1)*q ∧
      (r : ℤ)+z =
        (((n-r)/(r-1) - (((n-r)/(r-1)-2*r-(n-r)%(r-1))/(r-2))+2)/2 : ℕ) ∧
      ((n : ℤ)+1)*r*((r : ℤ)-1) + (n : ℤ)*(r+z)*(r+z-1) ≤
        (n : ℤ)*((n : ℤ)-1)

-- The small blocks avoiding one high-degree point form a linear intersecting family.
-- Its size is bounded by the minimum of Fisher and the common-point/no-common-point bound.
def H2 : Prop :=
  ∀ (n r : ℕ) (K : Finset (Finset (Fin n))), 3 ≤ r → 2*r*r-r ≤ n →
    (∃ T ∈ K, T.card = r) → (∀ A ∈ K, r ≤ A.card) →
    (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
    (¬ ∃ T ⊆ K, T.card = 3 ∧ ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B) →
    2*n < K.card →
    ∃ d : ℕ, d ≤ n ∧ n+2*r ≤ r*d ∧ d ≤ (n-r)/(r-1)+1 ∧
      let s := (d+1)/2
      let k := s-1
      let C := min (n-1) (max ((n-2)/(r-1)) (k*(k-1)+1))
      let L : ℤ := 2*(n : ℤ)+1-d-C
      (2*(n : ℤ)+1)*r*((r : ℤ)-1) +
        L*((s : ℤ)*((s : ℤ)-1)-(r : ℤ)*((r : ℤ)-1)) ≤
          (n : ℤ)*((n : ℤ)-1) ∧
      (r = 3 → (n : ℤ) ≤ 6*((s : ℤ)-1) ∧ (n : ℤ) ≤ 2*L ∧
        L*(s : ℤ)*((s : ℤ)-1) ≤ (n : ℤ)*((n : ℤ)-1))

theorem certLarge (r t q u z : ℤ)
    (hr : 5 ≤ r) (ht : 0 ≤ t) (hq : 0 ≤ q) (hu : 0 ≤ u)
    (hz : 1 ≤ z) (huq : (r-2)*u ≤ q)
    (hcut : t+q-u ≤ 2*z-1) :
    2*r^2-r+r*t+(r-1)*q ≤ r*(r-1)+(r+z)*(r+z-1) := by
  have hr0 : 0 ≤ r := by omega
  have hqu : 3*u ≤ q := by
    nlinarith only [huq, mul_nonneg (show 0 ≤ r-5 by omega) hu]
  by_cases hz1 : z = 1
  · subst z
    have hu0 : u = 0 := by omega
    have htq : t+q ≤ 1 := by omega
    have hm := mul_nonneg hr0 (show 0 ≤ 1-t-q by omega)
    nlinarith only [hm, hq]
  by_cases hz2 : z = 2
  · subst z
    have hu1 : u ≤ 1 := by omega
    by_cases h0 : u = 0
    · have htq : t+q ≤ 3 := by omega
      have hm := mul_nonneg hr0 (show 0 ≤ 3-t-q by omega)
      nlinarith only [hm, hq]
    · have h1 : u = 1 := by omega
      have hqmin : r-2 ≤ q := by simpa [h1] using huq
      have htq : t+q ≤ 4 := by omega
      have hm := mul_nonneg hr0 (show 0 ≤ 4-t-q by omega)
      nlinarith only [hm, hqmin]
  · have hz3 : 3 ≤ z := by omega
    have hE : r*t+(r-1)*q ≤ (r+1)*(t+q-u) := by
      nlinarith only [ht, huq, mul_nonneg (show 0 ≤ r-5 by omega) hu]
    have hB := mul_le_mul_of_nonneg_left hcut (show 0 ≤ r+1 by omega)
    have hC := mul_nonneg (show 0 ≤ z-3 by omega) (show 0 ≤ z by omega)
    nlinarith only [hE, hB, hC]

theorem certFourLarge (t q u z : ℤ)
    (ht : 0 ≤ t) (hz : 5 ≤ z) (huq : 2*u ≤ q)
    (hcut : t+q-u ≤ 2*z-1) :
    28+4*t+3*q ≤ 12+(4+z)*(3+z) := by
  have hE : 4*t+3*q ≤ 6*(t+q-u) := by omega
  have hF : 4*t+3*q ≤ 6*(2*z-1) := by omega
  have hC := mul_nonneg (show 0 ≤ z-5 by omega) (show 0 ≤ z by omega)
  nlinarith only [hF, hC]

theorem certFourSmall (t q u z : ℤ)
    (ht : 0 ≤ t) (hz : z ≤ 4) (huq : 2*u ≤ q)
    (hcut : t+q-u ≤ 2*z-1) :
    28+4*t+3*q ≤ 70 := by omega

theorem certNotA (N R S : ℤ) (hN : 0 < N) (hR : 0 ≤ R)
    (hs : N ≤ R+S) (ha : (N+1)*R+N*S ≤ N*(N-1)) : False := by
  have hm := mul_le_mul_of_nonneg_left hs (le_of_lt hN)
  nlinarith only [hm, ha, hR, hN]

theorem certTail (N s L : ℤ)
    (hn : 72 ≤ N) (hs : N ≤ 6*(s-1)) (hL : N ≤ 2*L)
    (hcost : L*s*(s-1) ≤ N*(N-1)) : False := by
  have hs0 : 0 ≤ s-1 := by omega
  have hL0 : 0 ≤ L := by omega
  have hsq := mul_nonneg (show 0 ≤ 6*(s-1)-N by omega)
    (show 0 ≤ 6*(s-1)+N by omega)
  have h36 : N*N ≤ 36*(s*(s-1)) := by nlinarith only [hsq, hs0]
  have hm1 := mul_le_mul_of_nonneg_left h36 hL0
  have hm2 := mul_le_mul_of_nonneg_right hL (mul_self_nonneg N)
  have hm3 := mul_le_mul_of_nonneg_right hn (mul_self_nonneg N)
  nlinarith only [hm1, hm2, hm3, hcost, hn]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem certFiniteThree : ∀ (n d : Fin 72),
    let U := (n.val-3)/(3-1)
    let a := (U-(U-2*3-(n.val-3)%(3-1))/(3-2)+2)/2
    let s := (d.val+1)/2
    let k := s-1
    let C := min (n.val-1) (max ((n.val-2)/(3-1)) (k*(k-1)+1))
    let L : ℤ := 2*(n.val : ℤ)+1-d.val-C
    2*3*3-3 ≤ n.val → n.val+2*3 ≤ 3*d.val → d.val ≤ U+1 →
    ((n.val : ℤ)+1)*3*(3-1)+(n.val : ℤ)*a*((a : ℤ)-1) ≤
      (n.val : ℤ)*((n.val : ℤ)-1) →
    (2*(n.val : ℤ)+1)*3*(3-1)+L*((s : ℤ)*((s : ℤ)-1)-3*(3-1)) ≤
      (n.val : ℤ)*((n.val : ℤ)-1) → False := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem certFiniteFour : ∀ (n d : Fin 71),
    let U := (n.val-4)/(4-1)
    let a := (U-(U-2*4-(n.val-4)%(4-1))/(4-2)+2)/2
    let s := (d.val+1)/2
    let k := s-1
    let C := min (n.val-1) (max ((n.val-2)/(4-1)) (k*(k-1)+1))
    let L : ℤ := 2*(n.val : ℤ)+1-d.val-C
    2*4*4-4 ≤ n.val → n.val+2*4 ≤ 4*d.val → d.val ≤ U+1 →
    ((n.val : ℤ)+1)*4*(4-1)+(n.val : ℤ)*a*((a : ℤ)-1) ≤
      (n.val : ℤ)*((n.val : ℤ)-1) →
    (2*(n.val : ℤ)+1)*4*(4-1)+L*((s : ℤ)*((s : ℤ)-1)-4*(4-1)) ≤
      (n.val : ℤ)*((n.val : ℤ)-1) → False := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n r K hr gap pack witness size linear degree many disorder nonsplit tri
  by_contra hn
  have hbig : 2*n < K.card := by omega
  obtain ⟨t,q,u,z,ht,hq,hu,hz,huq,hcut,hn_eq,ha_eq,hA⟩ :=
    h1 n r K hr gap witness size linear tri hbig
  obtain ⟨d,hdn,hdb,hdU,hB,hTail⟩ :=
    h2 n r K hr gap witness size linear tri hbig
  have hrle : r ≤ n := by
    obtain ⟨T, hTK, hTcard⟩ := witness
    rw [← hTcard]
    simpa using Finset.card_le_univ T
  have hnpos : 0 < (n : ℤ) := by omega
  have hrI : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
  have hR : 0 ≤ (r : ℤ)*((r : ℤ)-1) := mul_nonneg (by omega) (by omega)
  by_cases hr5 : 5 ≤ r
  · have hsum : (n : ℤ) ≤ (r : ℤ)*((r : ℤ)-1)+((r : ℤ)+z)*((r : ℤ)+z-1) := by
      rw [hn_eq]
      exact certLarge (r : ℤ) t q u z (by exact_mod_cast hr5) ht hq hu hz huq hcut
    exact certNotA _ _ _ hnpos hR hsum (by simpa only [mul_assoc] using hA)
  by_cases hr3 : r = 3
  · subst r
    by_cases hn72 : 72 ≤ n
    · obtain ⟨hS,hL,hcost⟩ := hTail rfl
      exact certTail (n : ℤ) _ _ (by exact_mod_cast hn72) hS hL hcost
    · have hnlt : n < 72 := by omega
      have hdlt : d < 72 := by omega
      rw [ha_eq] at hA
      exact certFiniteThree ⟨n,hnlt⟩ ⟨d,hdlt⟩ gap hdb hdU hA hB
  · have hr4 : r = 4 := by omega
    subst r
    have huq' : 2*u ≤ q := by nlinarith only [huq]
    have hn_eq' : (n : ℤ) = 28+4*t+3*q := by nlinarith only [hn_eq]
    by_cases hz5 : 5 ≤ z
    · have hs : (n : ℤ) ≤ (4 : ℤ)*3+(4+z)*(4+z-1) := by
        rw [hn_eq']
        have hh := certFourLarge t q u z ht hz5 huq' hcut
        nlinarith only [hh]
      exact certNotA _ _ _ hnpos hR hs (by simpa only [mul_assoc] using hA)
    · have hnle : (n : ℤ) ≤ 70 := by
        rw [hn_eq']
        exact certFourSmall t q u z ht (by omega) huq' hcut
      have hnlt : n < 71 := by omega
      have hdlt : d < 71 := by omega
      rw [ha_eq] at hA
      exact certFiniteFour ⟨n,hnlt⟩ ⟨d,hdlt⟩ gap hdb hdU hA hB

end OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
