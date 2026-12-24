module

public import J1J2.MomentDigits

@[expose] public section
noncomputable section

namespace FrustratedXXZ.Crown

open TorusFee TorusFee.Moment

theorem m0_2 : entry 0 2 = (1)*entry 2 0 := by
  rw [Moment.symm 0 2]
  ring

theorem m1_1 : entry 1 1 = (-1/2)*entry 2 0 + (3/2)*entry 2 2 := by
  have h := recur 0 1
  norm_num at h
  linarith only [h,m0_2]

theorem m3_1 : entry 3 1 = (-2/5)*entry 0 0 + (1/2)*entry 2 0 + (9/10)*entry 2 2 := by
  have h := recur 1 0
  norm_num at h
  linarith only [h,m1_1]

theorem m1_3 : entry 1 3 = (-2/5)*entry 0 0 + (1/2)*entry 2 0 + (9/10)*entry 2 2 := by
  rw [Moment.symm 1 3]
  exact m3_1

theorem m4_2 : entry 4 2 = (-12/35)*entry 0 0 + (5/7)*entry 2 0 + (22/35)*entry 2 2 := by
  have h := recur 2 1
  norm_num at h
  linarith only [h,m3_1,m1_1]

theorem m2_4 : entry 2 4 = (-12/35)*entry 0 0 + (5/7)*entry 2 0 + (22/35)*entry 2 2 := by
  rw [Moment.symm 2 4]
  exact m4_2

theorem m3_3 : entry 3 3 = (-6/25)*entry 0 0 + (-1/10)*entry 2 0 + (67/50)*entry 2 2 := by
  have h := recur 1 2
  norm_num at h
  linarith only [h,m1_3,m0_2]

theorem m5_3 : entry 5 3 = (-86/175)*entry 0 0 + (39/70)*entry 2 0 + (327/350)*entry 2 2 := by
  have h := recur 3 2
  norm_num at h
  linarith only [h,m3_3,m4_2]

theorem m3_5 : entry 3 5 = (-86/175)*entry 0 0 + (39/70)*entry 2 0 + (327/350)*entry 2 2 := by
  rw [Moment.symm 3 5]
  exact m5_3

theorem m4_4 : entry 4 4 = (-272/1225)*entry 0 0 + (34/245)*entry 2 0 + (1327/1225)*entry 2 2 := by
  have h := recur 2 3
  norm_num at h
  linarith only [h,m2_4,m3_3,m1_3]

theorem m4_0 : entry 4 0 = (-8/35)*entry 0 0 + (8/7)*entry 2 0 + (3/35)*entry 2 2 := by
  have h := recur 0 3
  norm_num at h
  linarith only [h,Moment.symm 0 4,Moment.symm 1 3,Moment.symm 2 4,m4_2,m3_1]

theorem m0_4 : entry 0 4 = (-8/35)*entry 0 0 + (8/7)*entry 2 0 + (3/35)*entry 2 2 := by
  rw [Moment.symm 0 4]
  exact m4_0

theorem m5_1 : entry 5 1 = (-18/35)*entry 0 0 + (31/42)*entry 2 0 + (163/210)*entry 2 2 := by
  have h := recur 3 0
  norm_num at h
  linarith only [h,m3_1,m4_0]

theorem m1_5 : entry 1 5 = (-18/35)*entry 0 0 + (31/42)*entry 2 0 + (163/210)*entry 2 2 := by
  rw [Moment.symm 1 5]
  exact m5_1

theorem m6_2 : entry 6 2 = (-16/35)*entry 0 0 + (206/231)*entry 2 0 + (653/1155)*entry 2 2 := by
  have h := recur 4 1
  norm_num at h
  linarith only [h,m4_2,m5_1,m3_1]

theorem m2_6 : entry 2 6 = (-16/35)*entry 0 0 + (206/231)*entry 2 0 + (653/1155)*entry 2 2 := by
  rw [Moment.symm 2 6]
  exact m6_2

theorem m7_3 : entry 7 3 = (-1306/2275)*entry 0 0 + (7459/10010)*entry 2 0 + (41487/50050)*entry 2 2 := by
  have h := recur 5 2
  norm_num at h
  linarith only [h,m5_3,m6_2,m4_2]

theorem m3_7 : entry 3 7 = (-1306/2275)*entry 0 0 + (7459/10010)*entry 2 0 + (41487/50050)*entry 2 2 := by
  rw [Moment.symm 3 7]
  exact m7_3

theorem m6_4 : entry 6 4 = (-556/1225)*entry 0 0 + (1867/2695)*entry 2 0 + (10256/13475)*entry 2 2 := by
  have h := recur 4 3
  norm_num at h
  linarith only [h,m4_4,m5_3,m3_3]

theorem m8_4 : entry 8 4 = (-8536/15925)*entry 0 0 + (89356/105105)*entry 2 0 + (360433/525525)*entry 2 2 := by
  have h := recur 6 3
  norm_num at h
  linarith only [h,m6_4,m7_3,m5_3]

theorem m4_8 : entry 4 8 = (-8536/15925)*entry 0 0 + (89356/105105)*entry 2 0 + (360433/525525)*entry 2 2 := by
  rw [Moment.symm 4 8]
  exact m8_4

theorem m5_5 : entry 5 5 = (-86/245)*entry 0 0 + (71/882)*entry 2 0 + (5603/4410)*entry 2 2 := by
  have h := recur 3 4
  norm_num at h
  linarith only [h,m3_5,m4_4,m2_4]

theorem m7_5 : entry 7 5 = (-8682/15925)*entry 0 0 + (378907/630630)*entry 2 0 + (2977651/3153150)*entry 2 2 := by
  have h := recur 5 4
  norm_num at h
  linarith only [h,m5_5,m6_4,m4_4]

theorem m9_5 : entry 9 5 = (-9742/15925)*entry 0 0 + (246833/324870)*entry 2 0 + (1383869/1624350)*entry 2 2 := by
  have h := recur 7 4
  norm_num at h
  linarith only [h,m7_5,m8_4,m6_4]

theorem m5_9 : entry 5 9 = (-9742/15925)*entry 0 0 + (246833/324870)*entry 2 0 + (1383869/1624350)*entry 2 2 := by
  rw [Moment.symm 5 9]
  exact m9_5

theorem m4_6 : entry 4 6 = (-556/1225)*entry 0 0 + (1867/2695)*entry 2 0 + (10256/13475)*entry 2 2 := by
  rw [Moment.symm 4 6]
  exact m6_4

theorem m6_6 : entry 6 6 = (-408/1225)*entry 0 0 + (62644/266805)*entry 2 0 + (1465117/1334025)*entry 2 2 := by
  have h := recur 4 5
  norm_num at h
  linarith only [h,m4_6,m5_5,m3_5]

theorem m5_7 : entry 5 7 = (-8682/15925)*entry 0 0 + (378907/630630)*entry 2 0 + (2977651/3153150)*entry 2 2 := by
  rw [Moment.symm 5 7]
  exact m7_5

theorem m7_7 : entry 7 7 = (-2482/5915)*entry 0 0 + (495317/2576574)*entry 2 0 + (15812081/12882870)*entry 2 2 := by
  have h := recur 5 6
  norm_num at h
  linarith only [h,m5_7,m6_6,m4_6]

theorem m6_0 : entry 6 0 = (-12/35)*entry 0 0 + (277/231)*entry 2 0 + (166/1155)*entry 2 2 := by
  have h := recur 0 5
  norm_num at h
  linarith only [h,Moment.symm 0 6,Moment.symm 1 5,Moment.symm 2 6,m6_2,m5_1]

theorem m0_6 : entry 0 6 = (-12/35)*entry 0 0 + (277/231)*entry 2 0 + (166/1155)*entry 2 2 := by
  rw [Moment.symm 0 6]
  exact m6_0

theorem m7_1 : entry 7 1 = (-262/455)*entry 0 0 + (5119/6006)*entry 2 0 + (21727/30030)*entry 2 2 := by
  have h := recur 5 0
  norm_num at h
  linarith only [h,m5_1,m6_0,m4_0]

theorem m1_7 : entry 1 7 = (-262/455)*entry 0 0 + (5119/6006)*entry 2 0 + (21727/30030)*entry 2 2 := by
  rw [Moment.symm 1 7]
  exact m7_1

theorem m8_2 : entry 8 2 = (-1188/2275)*entry 0 0 + (14683/15015)*entry 2 0 + (40864/75075)*entry 2 2 := by
  have h := recur 6 1
  norm_num at h
  linarith only [h,m6_2,m7_1,m5_1]

theorem m2_8 : entry 2 8 = (-1188/2275)*entry 0 0 + (14683/15015)*entry 2 0 + (40864/75075)*entry 2 2 := by
  rw [Moment.symm 2 8]
  exact m8_2

theorem m9_3 : entry 9 3 = (-202/325)*entry 0 0 + (61513/72930)*entry 2 0 + (283729/364650)*entry 2 2 := by
  have h := recur 7 2
  norm_num at h
  linarith only [h,m7_3,m8_2,m6_2]

theorem m3_9 : entry 3 9 = (-202/325)*entry 0 0 + (61513/72930)*entry 2 0 + (283729/364650)*entry 2 2 := by
  rw [Moment.symm 3 9]
  exact m9_3

theorem m10_4 : entry 10 4 = (-9316/15925)*entry 0 0 + (31648213/33948915)*entry 2 0 + (110802754/169744575)*entry 2 2 := by
  have h := recur 8 3
  norm_num at h
  linarith only [h,m8_4,m9_3,m7_3]

theorem m4_10 : entry 4 10 = (-9316/15925)*entry 0 0 + (31648213/33948915)*entry 2 0 + (110802754/169744575)*entry 2 2 := by
  rw [Moment.symm 4 10]
  exact m10_4

theorem m8_6 : entry 8 6 = (-8228/15925)*entry 0 0 + (2427479/3468465)*entry 2 0 + (14165222/17342325)*entry 2 2 := by
  have h := recur 6 5
  norm_num at h
  linarith only [h,m6_6,m7_5,m5_5]

theorem m6_8 : entry 6 8 = (-8228/15925)*entry 0 0 + (2427479/3468465)*entry 2 0 + (14165222/17342325)*entry 2 2 := by
  rw [Moment.symm 6 8]
  exact m8_6

end FrustratedXXZ.Crown
