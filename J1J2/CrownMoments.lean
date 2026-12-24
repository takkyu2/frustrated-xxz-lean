module

public import J1J2.CrownTable
public import J1J2.CrownWindow

@[expose] public section
noncomputable section

namespace FrustratedXXZ.Crown

open TorusFee TorusFee.Moment

def primary : ℝ := (-249/700)*entry 0 0 + (53/140)*entry 2 0 + (171/175)*entry 2 2

set_option maxHeartbeats 5000000 in
theorem primary_sum : Sums (takeGrid filterW) primary := by
  apply ((((((Moment.mono 0 2).scale (1/16)).add
    ((Moment.mono 1 1).scale (1/8))).add
    (((Moment.mono 1 3).scale (-3/8)).add
    ((Moment.mono 2 0).scale (1/16)))).add
    ((((Moment.mono 2 2).scale (-3/4)).add
    ((Moment.mono 2 4).scale (9/16))).add
    (((Moment.mono 3 1).scale (-3/8)).add
    ((Moment.mono 3 3).scale (9/8))))).add
    ((Moment.mono 4 2).scale (9/16))).congr
  · intro u v
    dsimp only [takeGrid,filterW]
    ring
  rw [m0_2,m1_1,m1_3,m2_4,m3_1,m3_3,m4_2,primary]
  ring

theorem primary_bound :
    282862698/1000000000 ≤ primary ∧ primary ≤ 282862707/1000000000 := by
  unfold primary
  constructor <;> linarith only [base00,base10,base11]

def first : ℝ := (-509/1225)*entry 0 0 + (377/980)*entry 2 0 + (5051/4900)*entry 2 2

set_option maxHeartbeats 5000000 in
theorem first_sum : Sums (takeGrid (fun x y => filterW x y*x)) first := by
  apply ((((((Moment.mono 1 3).scale (1/16)).add
    ((Moment.mono 2 2).scale (1/8))).add
    (((Moment.mono 2 4).scale (-3/8)).add
    ((Moment.mono 3 1).scale (1/16)))).add
    ((((Moment.mono 3 3).scale (-3/4)).add
    ((Moment.mono 3 5).scale (9/16))).add
    (((Moment.mono 4 2).scale (-3/8)).add
    ((Moment.mono 4 4).scale (9/8))))).add
    ((Moment.mono 5 3).scale (9/16))).congr
  · intro u v
    dsimp only [takeGrid,filterW]
    ring
  rw [m1_3,m2_4,m3_1,m3_3,m3_5,m4_2,m4_4,m5_3,first]
  ring

theorem first_bound :
    235665153/1000000000 ≤ first ∧ first ≤ 235665163/1000000000 := by
  unfold first
  constructor <;> linarith only [base00,base10,base11]

def side : ℝ := (-2757/4900)*entry 0 0 + (8109/10780)*entry 2 0 + (21841/26950)*entry 2 2

set_option maxHeartbeats 5000000 in
theorem side_sum : Sums (takeGrid (fun x y => filterW x y*y)) side := by
  apply (((((((Moment.mono 0 2).scale (-1/16)).add
    ((Moment.mono 0 4).scale (1/16))).add
    (((Moment.mono 1 1).scale (-1/8)).add
    ((Moment.mono 1 3).scale (1/2)))).add
    ((((Moment.mono 1 5).scale (-3/8)).add
    ((Moment.mono 2 0).scale (-1/16))).add
    (((Moment.mono 2 2).scale (7/8)).add
    ((Moment.mono 2 4).scale (-21/16))))).add
    (((((Moment.mono 2 6).scale (9/16)).add
    ((Moment.mono 3 1).scale (1/2))).add
    (((Moment.mono 3 3).scale (-15/8)).add
    ((Moment.mono 3 5).scale (9/8)))).add
    ((((Moment.mono 4 0).scale (1/16)).add
    ((Moment.mono 4 2).scale (-21/16))).add
    (((Moment.mono 4 4).scale (9/8)).add
    ((Moment.mono 5 1).scale (-3/8)))))).add
    (((Moment.mono 5 3).scale (9/8)).add
    ((Moment.mono 6 2).scale (9/16)))).congr
  · intro u v
    dsimp only [takeGrid,filterW]
    ring
  rw [m0_2,m0_4,m1_1,m1_3,m1_5,m2_4,m2_6,m3_1,m3_3,m3_5,m4_0,m4_2,m4_4,m5_1,m5_3,m6_2,side]
  ring

theorem side_bound :
    218279944/1000000000 ≤ side ∧ side ≤ 218279955/1000000000 := by
  unfold side
  constructor <;> linarith only [base00,base10,base11]

def improve : ℝ := (-1759293/2957500)*entry 0 0 + (301524043/165915750)*entry 2 0 + (-2028277057/1659157500)*entry 2 2

set_option maxHeartbeats 5000000 in
theorem improve_sum : Sums (takeGrid (fun x y => filterW x y*Moment.base x y)) improve := by
  apply (((((((Moment.mono 0 4).scale (51/1600)).add
    ((Moment.mono 1 5).scale (-227/1600))).add
    (((Moment.mono 2 2).scale (-51/800)).add
    ((Moment.mono 2 6).scale (27/160)))).add
    ((((Moment.mono 3 3).scale (227/800)).add
    ((Moment.mono 3 7).scale (-387/800))).add
    (((Moment.mono 4 0).scale (51/1600)).add
    ((Moment.mono 4 4).scale (-27/80))))).add
    (((((Moment.mono 4 8).scale (243/320)).add
    ((Moment.mono 5 1).scale (-227/1600))).add
    (((Moment.mono 5 5).scale (387/400)).add
    ((Moment.mono 5 9).scale (81/64)))).add
    ((((Moment.mono 6 2).scale (27/160)).add
    ((Moment.mono 6 6).scale (-243/160))).add
    (((Moment.mono 7 3).scale (-387/800)).add
    ((Moment.mono 7 7).scale (-81/32)))))).add
    (((Moment.mono 8 4).scale (243/320)).add
    ((Moment.mono 9 5).scale (81/64)))).congr
  · intro u v
    dsimp only [takeGrid,filterW,Moment.base,Moment.test]
    ring
  rw [m0_4,m1_5,m2_6,m3_3,m3_7,m4_0,m4_4,m4_8,m5_1,m5_5,m5_9,m6_2,m6_6,m7_3,m7_7,m8_4,m9_5,improve]
  ring

theorem improve_bound :
    22597838/1000000000 ≤ improve ∧ improve ≤ 22597854/1000000000 := by
  unfold improve
  constructor <;> linarith only [base00,base10,base11]

def second : ℝ := (-192161/113750)*entry 0 0 + (6813587639/1333707375)*entry 2 0 + (-45605191301/13337073750)*entry 2 2

set_option maxHeartbeats 5000000 in
theorem second_sum : Sums (takeGrid (fun x y => filterW x y*Moment.boost x y)) second := by
  apply ((((((((Moment.mono 0 4).scale (289/800)).add
    ((Moment.mono 0 6).scale (-289/1600))).add
    (((Moment.mono 1 5).scale (-153/100)).add
    ((Moment.mono 1 7).scale (153/200)))).add
    ((((Moment.mono 2 2).scale (-289/400)).add
    ((Moment.mono 2 4).scale (289/1600))).add
    (((Moment.mono 2 6).scale (-117/400)).add
    ((Moment.mono 2 8).scale (117/800))))).add
    (((((Moment.mono 3 3).scale (153/50)).add
    ((Moment.mono 3 5).scale (-153/200))).add
    (((Moment.mono 3 7).scale (81/20)).add
    ((Moment.mono 3 9).scale (-81/40)))).add
    ((((Moment.mono 4 0).scale (289/800)).add
    ((Moment.mono 4 2).scale (289/1600))).add
    (((Moment.mono 4 4).scale (117/200)).add
    ((Moment.mono 4 6).scale (-117/800)))))).add
    ((((((Moment.mono 4 8).scale (81/32)).add
    ((Moment.mono 4 10).scale (-81/64))).add
    (((Moment.mono 5 1).scale (-153/100)).add
    ((Moment.mono 5 3).scale (-153/200)))).add
    ((((Moment.mono 5 5).scale (-81/10)).add
    ((Moment.mono 5 7).scale (81/40))).add
    (((Moment.mono 6 0).scale (-289/1600)).add
    ((Moment.mono 6 2).scale (-117/400))))).add
    (((((Moment.mono 6 4).scale (-117/800)).add
    ((Moment.mono 6 6).scale (-81/16))).add
    (((Moment.mono 6 8).scale (81/64)).add
    ((Moment.mono 7 1).scale (153/200)))).add
    ((((Moment.mono 7 3).scale (81/20)).add
    ((Moment.mono 7 5).scale (81/40))).add
    (((Moment.mono 8 2).scale (117/800)).add
    ((Moment.mono 8 4).scale (81/32))))))).add
    ((((Moment.mono 8 6).scale (81/64)).add
    ((Moment.mono 9 3).scale (-81/40))).add
    ((Moment.mono 10 4).scale (-81/64)))).congr
  · intro u v
    dsimp only [takeGrid,filterW,Moment.boost,Moment.test]
    ring
  rw [m0_4,m0_6,m1_5,m1_7,m2_4,m2_6,m2_8,m3_3,m3_5,m3_7,m3_9,m4_0,m4_2,m4_4,m4_6,m4_8,m4_10,m5_1,m5_3,m5_5,m5_7,m6_0,m6_2,m6_4,m6_6,m6_8,m7_1,m7_3,m7_5,m8_2,m8_4,m8_6,m9_3,m10_4,second]
  ring

theorem second_bound :
    49534631/1000000000 ≤ second ∧ second ≤ 49534672/1000000000 := by
  unfold second
  constructor <;> linarith only [base00,base10,base11]

theorem totals : Totals filterW primary first side improve second :=
  ⟨primary_sum,first_sum,side_sum,improve_sum,second_sum⟩

end FrustratedXXZ.Crown
