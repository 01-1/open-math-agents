import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1
import Mathlib

/-!
The bounded part of the `q = 3 mod 8` witness problem is checked by a table
of modular exponentiation certificates. The unbounded tail remains a hypothesis.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R2

-- Fixed-depth modular powering adapted from the merged search certificates.
private def modPower (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f + 1, a, e => (modPower m f a (e / 16)) ^ 16 * a ^ (e % 16) % m

private theorem modPower_eq (m : ℕ) : ∀ f a e : ℕ, e < 16 ^ f → modPower m f a e = a ^ e % m
  | 0, a, e, h => by
    have he : e = 0 := by simpa using h
    rw [he, pow_zero]
    rfl
  | f + 1, a, e, h => by
    have hlt : e / 16 < 16 ^ f := by
      rw [pow_succ] at h
      omega
    unfold modPower
    rw [modPower_eq m f a (e / 16) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 16, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

private theorem from_certificate {q k x f : ℕ} (hx : x % 3 = 2)
    (hf : 2 * q ^ k < 16 ^ f)
    (hd : (modPower (5 * x) f 2 (2 * q ^ k) + 1) % (5 * x) = 0) :
    ∃ j y : ℕ, y % 3 = 2 ∧ y ∣ (2 ^ (2 * q ^ j) + 1) / 5 := by
  rw [modPower_eq _ _ _ _ hf, Nat.mod_add_mod] at hd
  exact ⟨k, x, hx, Nat.dvd_div_of_mul_dvd (Nat.dvd_of_mod_eq_zero hd)⟩

private def witnesses : List (ℕ × ℕ × ℕ × ℕ) := [
  (1259, 1, 28277141, 3), (1283, 3, 19505805679133, 8), (1291, 5, 530753573288142749, 14), (1307, 1, 684869, 3),
  (1427, 1, 713501, 3), (1451, 1, 133493, 3), (1459, 15, 1155817776740545539608356139895776390724705935597, 40), (1483, 2, 87971561, 6),
  (1499, 4, 1898429073744377, 11), (1523, 2, 9278117, 6), (1531, 1, 108970457, 3), (1571, 1, 691241, 3),
  (1579, 1, 6317, 3), (1619, 1, 12953, 3), (1627, 1, 45557, 3), (1667, 1, 38180969, 3),
  (1699, 1, 67961, 3), (1723, 2, 11874917, 6), (1747, 1, 27953, 3), (1787, 1, 264375929, 3),
  (1811, 1, 14489, 3), (1867, 2, 13942757, 6), (1907, 3, 138701792861, 9), (1931, 5, 15357035835386188373, 14),
  (1979, 3, 2512663423142933, 9), (1987, 1, 7949, 3), (2003, 2, 16048037, 6), (2011, 2, 257125213181, 6),
  (2027, 1, 16217, 3), (2083, 1, 5082521, 4), (2099, 1, 92357, 4), (2131, 1, 33584561, 4),
  (2179, 2, 2070145877, 6), (2203, 2, 1591852553, 6), (2243, 1, 71777, 4), (2251, 39, 167417239178893511071867043436536475912334455613528270581454256991108739634224685234857204917221886113154055696826340851358472802460029, 109),
  (2267, 2, 20557157, 6), (2339, 1, 355529, 4), (2347, 1, 628997, 4), (2371, 1, 493169, 4),
  (2411, 3, 17098242087821, 9), (2459, 1, 4150793, 4), (2467, 2, 754675037, 6), (2531, 1, 20249, 4),
  (2539, 1, 101561, 4), (2579, 3, 2703468179148557, 9), (2659, 2, 1640305193, 6), (2683, 1, 10733, 4),
  (2699, 4, 7853680935921749, 12), (2707, 2, 3722547293, 6), (2731, 1, 305873, 4), (2803, 1, 11213, 4),
  (2819, 1, 293177, 4), (2843, 1, 45021749, 4), (2851, 1, 250889, 4), (2939, 1, 199853, 4),
  (2963, 1, 896781581, 4), (2971, 2, 2236368435761, 7), (3011, 2, 7325752148357, 7), (3019, 5, 1003172357069164397, 15),
  (3067, 1, 12269, 4), (3083, 2, 38019557, 7), (3163, 1, 12653, 4), (3187, 1, 50993, 4),
  (3203, 1, 9557753, 4), (3251, 5, 2905191965845130009, 15), (3259, 1, 13037, 4), (3299, 1, 26393, 4),
  (3307, 1, 13229, 4), (3323, 2, 44169317, 7), (3331, 1, 1252457, 4), (3347, 10, 19759463390953464203380153044421397489, 30),
  (3371, 1, 2534993, 4), (3467, 1, 27737, 4), (3491, 1, 69821, 4), (3499, 1, 13997, 4),
  (3539, 1, 2491457, 4), (3547, 1, 18955169, 4), (3571, 1, 553747829, 4), (3643, 2, 53085797, 7),
  (3659, 1, 468353, 4), (3691, 1, 103349, 4), (3739, 1, 14957, 4), (3779, 1, 166502741, 4),
  (3803, 2, 6826445849, 7), (3851, 1, 30809, 4), (3907, 1, 15629, 4), (3923, 1, 4315301, 4),
  (3931, 1, 298757, 4), (3947, 2, 23498203082297, 7), (4003, 9, 427178953034619932027369886581904503801, 28), (4019, 17, 11768556143628767928424358316534575587949477103241283067608169449, 52),
  (4027, 1, 64433, 4), (4051, 1, 11634473, 4), (4091, 7, 186334753254947190745433530397, 22), (4099, 3, 48209407609301, 10),
  (4139, 1, 33113, 4), (4211, 3, 4181612172137, 10), (4219, 1, 168761, 4), (4243, 3, 507209261062481, 10),
  (4259, 3, 475268736462809, 10), (4283, 1, 5276657, 4), (4339, 2, 252431356769, 7), (4363, 1, 44781833, 4),
  (4451, 1, 1437405941, 4), (4483, 1, 233117, 4), (4507, 1, 5534597, 4), (4523, 1, 524669, 4),
  (4547, 4, 12384494749135325933, 13), (4603, 1, 18413, 4), (4643, 7, 170598836650079675030855850842597, 22), (4651, 2, 425021626049, 7),
  (4691, 1, 37529, 4), (4723, 1, 5459789, 4), (4787, 1, 325517, 4), (4931, 1, 98621, 4),
  (4987, 1, 19949, 4)
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
private theorem witness_checks : witnesses.all (fun w =>
    w.2.2.1 % 3 == 2 && (decide (2 * w.1 ^ w.2.1 < 16 ^ w.2.2.2) &&
      (modPower (5 * w.2.2.1) w.2.2.2 2 (2 * w.1 ^ w.2.1) + 1) % (5 * w.2.2.1) == 0)) = true := by
  decide +kernel

private def cover : List (ℕ × ℕ) := [
  (0, 3), (1, 7), (2, 23), (3, 3), (4, 5), (5, 11), (6, 3), (7, 1), (8, 7), (9, 3),
  (10, 1), (11, 1), (12, 3), (13, 1), (14, 5), (15, 3), (16, 11), (17, 13), (18, 3), (19, 5),
  (20, 29), (21, 3), (22, 7), (23, 19), (24, 3), (25, 23), (26, 17), (27, 3), (28, 1), (29, 5),
  (30, 3), (31, 1), (32, 1), (33, 3), (34, 5), (35, 1), (36, 3), (37, 1), (38, 11), (39, 3),
  (40, 1), (41, 1), (42, 3), (43, 7), (44, 5), (45, 3), (46, 1), (47, 1), (48, 3), (49, 5),
  (50, 7), (51, 3), (52, 1), (53, 1), (54, 3), (55, 31), (56, 13), (57, 3), (58, 1), (59, 5),
  (60, 3), (61, 19), (62, 1), (63, 3), (64, 5), (65, 1), (66, 3), (67, 37), (68, 1), (69, 3),
  (70, 41), (71, 7), (72, 3), (73, 1), (74, 5), (75, 3), (76, 1), (77, 17), (78, 3), (79, 5),
  (80, 19), (81, 3), (82, 11), (83, 1), (84, 3), (85, 7), (86, 31), (87, 3), (88, 1), (89, 5),
  (90, 3), (91, 1), (92, 7), (93, 3), (94, 5), (95, 13), (96, 3), (97, 1), (98, 1), (99, 3),
  (100, 1), (101, 1), (102, 3), (103, 1), (104, 5), (105, 3), (106, 7), (107, 29), (108, 3), (109, 5),
  (110, 1), (111, 3), (112, 1), (113, 7), (114, 3), (115, 11), (116, 1), (117, 3), (118, 19), (119, 5),
  (120, 3), (121, 13), (122, 1), (123, 3), (124, 5), (125, 1), (126, 3), (127, 7), (128, 17), (129, 3),
  (130, 1), (131, 1), (132, 3), (133, 1), (134, 5), (135, 3), (136, 29), (137, 11), (138, 3), (139, 5),
  (140, 23), (141, 3), (142, 1), (143, 1), (144, 3), (145, 17), (146, 1), (147, 3), (148, 7), (149, 5),
  (150, 3), (151, 1), (152, 41), (153, 3), (154, 5), (155, 7), (156, 3), (157, 1), (158, 1), (159, 3),
  (160, 13), (161, 47), (162, 3), (163, 23), (164, 5), (165, 3), (166, 1), (167, 1), (168, 3), (169, 5),
  (170, 11), (171, 3), (172, 1), (173, 13), (174, 3), (175, 19), (176, 7), (177, 3), (178, 37), (179, 5),
  (180, 3), (181, 11), (182, 1), (183, 3), (184, 5), (185, 1), (186, 3), (187, 1), (188, 1), (189, 3),
  (190, 7), (191, 1), (192, 3), (193, 41), (194, 5), (195, 3), (196, 17), (197, 7), (198, 3), (199, 5),
  (200, 1), (201, 3), (202, 1), (203, 11), (204, 3), (205, 1), (206, 1), (207, 3), (208, 47), (209, 5),
  (210, 3), (211, 7), (212, 13), (213, 3), (214, 5), (215, 37), (216, 3), (217, 1), (218, 7), (219, 3),
  (220, 1), (221, 1), (222, 3), (223, 29), (224, 5), (225, 3), (226, 1), (227, 1), (228, 3), (229, 5),
  (230, 17), (231, 3), (232, 7), (233, 1), (234, 3), (235, 1), (236, 11), (237, 3), (238, 13), (239, 5),
  (240, 3), (241, 31), (242, 43), (243, 3), (244, 5), (245, 1), (246, 3), (247, 11), (248, 1), (249, 3),
  (250, 1), (251, 13), (252, 3), (253, 7), (254, 5), (255, 3), (256, 1), (257, 1), (258, 3), (259, 5),
  (260, 7), (261, 3), (262, 1), (263, 1), (264, 3), (265, 1), (266, 1), (267, 3), (268, 1), (269, 5),
  (270, 3), (271, 1), (272, 31), (273, 3), (274, 5), (275, 41), (276, 3), (277, 13), (278, 23), (279, 3),
  (280, 11), (281, 7), (282, 3), (283, 1), (284, 5), (285, 3), (286, 1), (287, 1), (288, 3), (289, 5),
  (290, 13), (291, 3), (292, 1), (293, 1), (294, 3), (295, 7), (296, 1), (297, 3), (298, 17), (299, 5),
  (300, 3), (301, 23), (302, 7), (303, 3), (304, 5), (305, 1), (306, 3), (307, 1), (308, 19), (309, 3),
  (310, 29), (311, 1), (312, 3), (313, 11), (314, 5), (315, 3), (316, 7), (317, 1), (318, 3), (319, 5),
  (320, 53), (321, 3), (322, 1), (323, 7), (324, 3), (325, 1), (326, 37), (327, 3), (328, 43), (329, 5),
  (330, 3), (331, 1), (332, 17), (333, 3), (334, 5), (335, 11), (336, 3), (337, 7), (338, 1), (339, 3),
  (340, 1), (341, 1), (342, 3), (343, 1), (344, 5), (345, 3), (346, 11), (347, 23), (348, 3), (349, 5),
  (350, 1), (351, 3), (352, 1), (353, 1), (354, 3), (355, 13), (356, 1), (357, 3), (358, 7), (359, 5),
  (360, 3), (361, 1), (362, 1), (363, 3), (364, 5), (365, 7), (366, 3), (367, 1), (368, 11), (369, 3),
  (370, 23), (371, 43), (372, 3), (373, 53), (374, 5), (375, 3), (376, 1), (377, 1), (378, 3), (379, 5),
  (380, 1), (381, 3), (382, 1), (383, 17), (384, 3), (385, 1), (386, 7), (387, 3), (388, 59), (389, 5),
  (390, 3), (391, 61), (392, 1), (393, 3), (394, 5), (395, 1), (396, 3), (397, 29), (398, 41), (399, 3),
  (400, 7), (401, 11), (402, 3), (403, 19), (404, 5), (405, 3), (406, 1), (407, 7), (408, 3), (409, 5),
  (410, 1), (411, 3), (412, 11), (413, 1), (414, 3), (415, 1), (416, 23), (417, 3), (418, 1), (419, 5),
  (420, 3), (421, 7), (422, 19), (423, 3), (424, 5), (425, 1), (426, 3), (427, 31), (428, 7), (429, 3),
  (430, 1), (431, 1), (432, 3), (433, 13), (434, 5), (435, 3), (436, 1), (437, 37), (438, 3), (439, 5),
  (440, 1), (441, 3), (442, 7), (443, 47), (444, 3), (445, 11), (446, 13), (447, 3), (448, 1), (449, 5),
  (450, 3), (451, 17), (452, 61), (453, 3), (454, 5), (455, 29), (456, 3), (457, 43), (458, 31), (459, 3),
  (460, 19), (461, 67), (462, 3), (463, 7), (464, 5), (465, 3), (466, 1), (467, 11), (468, 3), (469, 5),
  (470, 7), (471, 3), (472, 13), (473, 1), (474, 3)
]

set_option maxRecDepth 25000 in
private theorem cover_domain : cover.map Prod.fst = List.range 475 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 1200000 in
private theorem interval_coverage : cover.all (fun w =>
    let q := 1203 + 8 * w.1
    (decide (1 < w.2 ∧ w.2 < q) && q % w.2 == 0) || witnesses.any (fun v => v.1 == q)) = true := by
  decide +kernel

/-- The certified finite range. -/
def H1 : Prop := ∀ q : ℕ, q.Prime → 1200 < q → q % 8 = 3 → q ≤ 5000 →
    ∃ k x : ℕ, x % 3 = 2 ∧ x ∣ (2 ^ (2 * q ^ k) + 1) / 5

/-- The unbounded tail. -/
def H2 : Prop := ∀ q : ℕ, q.Prime → 1200 < q → q % 8 = 3 →
    5000 < q →
    ∃ k x : ℕ, x % 3 = 2 ∧ x ∣ (2 ^ (2 * q ^ k) + 1) / 5

private theorem witness_at (q : ℕ) (hq : q.Prime) (hlo : 1200 < q) (hmod : q % 8 = 3) (hhi : q ≤ 5000) :
    ∃ w ∈ witnesses, w.1 = q := by
  let j : Fin 475 := ⟨(q - 1203) / 8, by omega⟩
  have hqj : 1203 + 8 * j.val = q := by dsimp [j]; omega
  have hjmem : j.val ∈ cover.map Prod.fst := by rw [cover_domain]; exact List.mem_range.mpr j.isLt
  obtain ⟨c, hc, hcj⟩ := List.mem_map.mp hjmem
  have hclass := List.all_eq_true.mp interval_coverage c hc
  dsimp only at hclass
  rw [hcj, hqj, Bool.or_eq_true] at hclass
  have hfound : witnesses.any (fun w => w.1 == q) = true := by
    rcases hclass with hbad | hgood
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbad
      have he := (hq.dvd_iff_eq (ne_of_gt hbad.1.1)).mp (Nat.dvd_of_mod_eq_zero hbad.2)
      exact (hbad.1.2.ne he.symm).elim
    · exact hgood
  obtain ⟨w, hw, he⟩ := List.any_eq_true.mp hfound
  exact ⟨w, hw, beq_iff_eq.mp he⟩

/-- Every entry in the finite range has a kernel-checked quotient witness. -/
theorem verified_finite_range : H1 := by
  intro q hq hlo hmod hhi
  obtain ⟨w, hw, hwq⟩ := witness_at q hq hlo hmod hhi
  have hcheck := List.all_eq_true.mp witness_checks w hw
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcheck
  rw [hwq] at hcheck
  exact from_certificate hcheck.1 hcheck.2.1 hcheck.2.2

-- The coprimality and residue lemmas for consecutive levels follow @Denyven's
-- merged reduction for the q = 1 mod 8 branch.
private theorem exponent_prime_avoids {q : ℕ} (hp : q.Prime) (hq : 5<q) (k : ℕ) :
    ¬ q ∣ 4^(q^k)+1 := by
  let : Fact q.Prime := ⟨hp⟩
  have frob (j : ℕ) : (4:ZMod q)^(q^j)=4 := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,pow_mul,ih,ZMod.pow_card]
  intro d
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr d
  push_cast at z
  rw [frob] at z
  have q5 : q ∣ 5 := (ZMod.natCast_eq_zero_iff _ _).mp (by norm_num at z ⊢; exact z)
  exact (Nat.not_le_of_gt hq) (Nat.le_of_dvd (by decide) q5)

private theorem primitive_layer {q : ℕ} (hp : q.Prime) (hq : 5<q) (k : ℕ) :
    let a := 4^(q^k)
    let c := (a^q+1)/(a+1)
    1<c ∧ (a+1).Coprime c ∧ c%3=1 := by
  intro a c
  have qodd := hp.odd_of_ne_two (by omega : q≠2)
  have apos : 2 ≤ a := by
    have h:=Nat.pow_le_pow_right (by decide : 0<4) (Nat.pow_pos hp.pos : 1 ≤ q^k)
    simpa [a] using (show 2 ≤ 4^1 from by decide).trans h
  have div : a+1∣a^q+1 := by simpa using qodd.nat_add_dvd_pow_add_pow a 1
  have eq : (a+1)*c=a^q+1 := Nat.mul_div_cancel' div
  have large : 1<c := by
    have h2 := Nat.pow_le_pow_right (show 0<a by omega) (show 2≤q by omega)
    have hw : a+1 < a^q+1 := by nlinarith
    by_contra! small
    have back := Nat.mul_le_mul_left (a+1) small
    rw [eq,Nat.mul_one] at back
    omega
  refine ⟨large,?_,?_⟩
  · apply Nat.coprime_of_dvd
    intro r hr ra rc
    have nr : ¬r ∣ a := fun h => hr.not_dvd_one ((Nat.dvd_add_iff_right h).mpr ra)
    have re : r≠2 := by
      rintro rfl
      exact nr ((by decide : 2∣4).trans (dvd_pow_self 4 (Nat.pow_pos hp.pos).ne'))
    let : Fact r.Prime := ⟨hr⟩
    have rq : r≠q := by rintro rfl; exact exponent_prime_avoids hr hq k ra
    have no : ¬r ∣ q := fun h => rq ((Nat.prime_dvd_prime_iff_eq hr hp).mp h)
    have lte := padicValNat.pow_add_pow (hr.odd_of_ne_two re) (y:=1) ra nr qodd
    rw [one_pow,padicValNat.eq_zero_of_not_dvd no,Nat.add_zero,←eq,
      padicValNat.mul (by omega : a+1≠0) (by omega : c≠0)] at lte
    have val := (padicValNat_dvd_iff_le (by omega : c≠0)).mp
      (show r^1∣c by simpa using rc)
    omega
  · have a3 : a≡1 [MOD 3] := by simpa only [one_pow] using
      (show 4≡1 [MOD 3] by decide).pow (q^k)
    have ap3 : a^q≡1 [MOD 3] := by simpa only [one_pow] using a3.pow q
    have s3 : (a+1)%3=2 := a3.add_right 1
    have t3 : (a^q+1)%3=2 := ap3.add_right 1
    have em := congrArg (fun x : ℕ => x%3) eq
    change ((a+1)*c)%3=(a^q+1)%3 at em
    rw [Nat.mul_mod,s3,t3] at em
    have : c%3=0 ∨ c%3=1 ∨ c%3=2 := by omega
    rcases this with h|h|h <;> simp_all

private theorem prime_factor_two_mod_three {u : ℕ} (hu : u % 3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ u ∧ p % 3 = 2 := by
  induction u using Nat.recOnMul with
  | zero => omega
  | one => omega
  | prime p hp => exact ⟨p, hp, dvd_rfl, hu⟩
  | mul u v ihu ihv =>
    by_cases h : u % 3 = 2
    · obtain ⟨p, hp, hd, hpm⟩ := ihu h
      exact ⟨p, hp, hd.mul_right v, hpm⟩
    · have hv : v % 3 = 2 := by
        rw [Nat.mul_mod] at hu
        have h₁ := Nat.mod_lt u (by decide : 0 < 3)
        have h₂ := Nat.mod_lt v (by decide : 0 < 3)
        interval_cases (u % 3) <;> interval_cases (v % 3) <;> omega
      obtain ⟨p, hp, hd, hpm⟩ := ihv hv
      exact ⟨p, hp, hd.mul_left u, hpm⟩

private theorem coprime_of_mod {x B : ℕ} (h : Nat.gcd x (B % x) = 1) : x.Coprime B := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, Nat.gcd_comm]
  exact h

private theorem coprime_div_of_mod {x B : ℕ} (hx : 0 < x) (hd : x ∣ B)
    (h : Nat.gcd x ((B % (x * x)) / x) = 1) : x.Coprime (B / x) := by
  obtain ⟨y, hy⟩ := hd
  rw [hy, Nat.mul_mod_mul_left, Nat.mul_div_cancel_left _ hx] at h
  rw [hy, Nat.mul_div_cancel_left _ hx]
  exact coprime_of_mod h

private theorem coprime_pair_in_layer {q j x f : ℕ} (hq : q.Prime) (hq5 : 5 < q)
    (hx : x % 3 = 2) (hf : 2 * q ^ (j+1) < 16 ^ f)
    (hdiv : (modPower (5*x) f 2 (2*q^(j+1)) + 1) % (5*x) = 0)
    (hold : Nat.gcd x ((modPower x f 2 (2*q^j) + 1) % x) = 1)
    (hfresh : Nat.gcd x (((modPower (x*x) f 2 (2*q^(j+1)) + 1) % (x*x)) / x) = 1) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≠ r ∧ p % 3 = 2 ∧ r % 3 = 2 ∧
      p ∣ 4^(q^(j+1)) + 1 ∧ r ∣ 4^(q^(j+1)) + 1 ∧
      ¬ p ∣ 4^(q^j) + 1 ∧ ¬ r ∣ 4^(q^j) + 1 := by
  let a := 4^(q^j)
  let B := a^q+1
  let C := B/(a+1)
  have hprev : 2*q^j < 16^f :=
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hq.pos (Nat.le_succ j))).trans_lt hf
  have heA : 2^(2*q^j)+1 = a+1 := by simp [a, pow_mul]
  have heB : 2^(2*q^(j+1))+1 = B := by simp [B, a, pow_succ q, pow_mul]
  rw [modPower_eq _ _ _ _ hf, Nat.mod_add_mod, heB] at hdiv hfresh
  rw [modPower_eq _ _ _ _ hprev, Nat.mod_add_mod, heA] at hold
  have hxB : x ∣ B := (dvd_mul_left _ _).trans (Nat.dvd_of_mod_eq_zero hdiv)
  have hxp : 0 < x := by omega
  have hcpA := coprime_of_mod hold
  have hcpB := coprime_div_of_mod hxp hxB hfresh
  have eqC : (a+1)*C=B := Nat.mul_div_cancel' (by
    simpa [B] using (hq.odd_of_ne_two (by omega)).nat_add_dvd_pow_add_pow a 1)
  have xC : x ∣ C := hcpA.dvd_of_dvd_mul_left (eqC.symm ▸ hxB)
  have cB : C ∣ B := eqC ▸ dvd_mul_left _ _
  have hclayer := primitive_layer hq hq5 j
  have hC3 : C % 3 = 1 := hclayer.2.2
  have hcopLayer : (a+1).Coprime C := hclayer.2.1
  obtain ⟨y, hy⟩ := xC
  have hDy : y ∣ B / x := Nat.dvd_div_of_mul_dvd (hy ▸ cB)
  have hxy := hcpB.coprime_dvd_right hDy
  have hy3 : y % 3 = 2 := by
    rw [hy, Nat.mul_mod, hx] at hC3
    have := Nat.mod_lt y (by decide : 0 < 3)
    interval_cases (y % 3) <;> omega
  obtain ⟨p, hp, hpx, hp3⟩ := prime_factor_two_mod_three hx
  obtain ⟨r, hr, hry, hr3⟩ := prime_factor_two_mod_three hy3
  have hpC : p ∣ C := hpx.trans (hy ▸ dvd_mul_right _ _)
  have hrC : r ∣ C := hry.trans (hy ▸ dvd_mul_left _ _)
  have hne : p ≠ r := fun he => hp.not_dvd_one (hxy.gcd_eq_one ▸ Nat.dvd_gcd hpx (he ▸ hry))
  have hnew (s : ℕ) (hs : s.Prime) (hc : s ∣ C) : ¬ s ∣ a+1 := fun h =>
    hs.not_dvd_one (hcopLayer.gcd_eq_one ▸ Nat.dvd_gcd h hc)
  have he : 4^(q^(j+1))+1 = B := by simp [B, a, pow_succ q, pow_mul]
  rw [he]
  exact ⟨p,r,hp,hr,hne,hp3,hr3,hpC.trans cB,hrC.trans cB,hnew p hp hpC,hnew r hr hrC⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
private theorem separations : witnesses.all (fun w =>
    decide (0 < w.2.1 ∧ w.2.1 ≤ 39) &&
    Nat.gcd w.2.2.1 ((modPower w.2.2.1 w.2.2.2 2 (2*w.1^(w.2.1-1)) + 1) % w.2.2.1) == 1 &&
    Nat.gcd w.2.2.1 (((modPower (w.2.2.1*w.2.2.1) w.2.2.2 2 (2*w.1^w.2.1) + 1) %
      (w.2.2.1*w.2.2.1)) / w.2.2.1) == 1) = true := by
  decide +kernel

/-- Every prime in the finite range has two distinct new prime divisors of residue two at one level. -/
theorem verified_two_new_factors (q : ℕ) (hq : q.Prime) (hlo : 1200 < q) (hmod : q % 8 = 3) (hhi : q ≤ 5000) :
    ∃ k p r : ℕ, 0 < k ∧ k ≤ 39 ∧ p.Prime ∧ r.Prime ∧ p ≠ r ∧ p % 3 = 2 ∧ r % 3 = 2 ∧
      p ∣ 4^(q^k)+1 ∧ r ∣ 4^(q^k)+1 ∧ ¬ p ∣ 4^(q^(k-1))+1 ∧ ¬ r ∣ 4^(q^(k-1))+1 := by
  obtain ⟨w, hw, hwq⟩ := witness_at q hq hlo hmod hhi
  have hgood := List.all_eq_true.mp witness_checks w hw
  have hsep := List.all_eq_true.mp separations w hw
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hwq] at hgood hsep
  generalize hk : w.2.1 = k at hgood hsep
  cases k with
  | zero => omega
  | succ j =>
    simp only [Nat.succ_sub_one] at hsep
    obtain ⟨p, r, h⟩ := coprime_pair_in_layer hq (by omega) hgood.1 hgood.2.1 hgood.2.2 hsep.1.2 hsep.2
    exact ⟨j+1, p, r, Nat.succ_pos _, hsep.1.1.2, h⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro covered remaining q hq hlo hmod
  by_cases hi : q ≤ 5000
  · exact covered q hq hlo hmod hi
  · exact remaining q hq hlo hmod (lt_of_not_ge hi)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R2
