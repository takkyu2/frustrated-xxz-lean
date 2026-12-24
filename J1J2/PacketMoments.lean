module

public import J1J2.MomentTable
public import J1J2.PacketWindow

@[expose] public section
noncomputable section

namespace FrustratedXXZ.Packet

open TorusFee TorusFee.Moment

def primary : ℝ := (201/1250)*entry 0 0 + (-429/500)*entry 2 0 + (4243/2500)*entry 2 2

set_option maxHeartbeats 5000000 in
theorem primary_sum : Sums (takeGrid filterW) primary := by
  apply (((((Moment.mono 0 0).scale (1/50)).add
    ((Moment.mono 1 1).scale (17/50))).add
    (((Moment.mono 1 3).scale (-14/25)).add
    ((Moment.mono 2 2).scale (12/25)))).add
    (((Moment.mono 3 1).scale (-14/25)).add
    ((Moment.mono 3 3).scale (32/25)))).congr
  · intro u v
    dsimp only [takeGrid,filterW]
    ring
  rw [m1_1,m1_3,m3_1,m3_3,primary]
  ring

theorem primary_bound :
    358900685/1000000000 ≤ primary ∧ primary ≤ 358900697/1000000000 := by
  unfold primary
  constructor <;> linarith only [base00,base10,base11]

def first : ℝ := (-472/30625)*entry 0 0 + (-16669/24500)*entry 2 0 + (207733/122500)*entry 2 2

set_option maxHeartbeats 5000000 in
theorem first_sum : Sums (takeGrid (fun x y => filterW x y*x)) first := by
  apply (((((Moment.mono 1 1).scale (1/50)).add
    ((Moment.mono 2 2).scale (17/50))).add
    (((Moment.mono 2 4).scale (-14/25)).add
    ((Moment.mono 3 3).scale (12/25)))).add
    (((Moment.mono 4 2).scale (-14/25)).add
    ((Moment.mono 4 4).scale (32/25)))).congr
  · intro u v
    dsimp only [takeGrid,filterW]
    ring
  rw [m1_1,m2_4,m3_3,m4_2,m4_4,first]
  ring

theorem first_bound :
    264529510/1000000000 ≤ first ∧ first ≤ 264529521/1000000000 := by
  unfold first
  constructor <;> linarith only [base00,base10,base11]

def side : ℝ := (-1469/1250)*entry 0 0 + (3953/1500)*entry 2 0 + (-3451/7500)*entry 2 2

set_option maxHeartbeats 5000000 in
theorem side_sum : Sums (takeGrid (fun x y => filterW x y*y)) side := by
  apply ((((((Moment.mono 0 0).scale (-1/50)).add
    ((Moment.mono 0 2).scale (1/50))).add
    (((Moment.mono 1 1).scale (-17/50)).add
    ((Moment.mono 1 3).scale (9/10)))).add
    ((((Moment.mono 1 5).scale (-14/25)).add
    ((Moment.mono 2 0).scale (1/50))).add
    (((Moment.mono 2 2).scale (-12/25)).add
    ((Moment.mono 2 4).scale (12/25))))).add
    (((((Moment.mono 3 1).scale (9/10)).add
    ((Moment.mono 3 3).scale (-12/5))).add
    (((Moment.mono 3 5).scale (32/25)).add
    ((Moment.mono 4 2).scale (12/25)))).add
    (((Moment.mono 5 1).scale (-14/25)).add
    ((Moment.mono 5 3).scale (32/25))))).congr
  · intro u v
    dsimp only [takeGrid,filterW]
    ring
  rw [m0_2,m1_1,m1_3,m1_5,m2_4,m3_1,m3_3,m3_5,m4_2,m5_1,m5_3,side]
  ring

theorem side_bound :
    244837545/1000000000 ≤ side ∧ side ≤ 244837565/1000000000 := by
  unfold side
  constructor <;> linarith only [base00,base10,base11]

def improve : ℝ := (-275061487/51756250)*entry 0 0 + (88506324713/5636255625)*entry 2 0 + (-585521287787/56362556250)*entry 2 2

set_option maxHeartbeats 5000000 in
theorem improve_sum : Sums (takeGrid (fun x y => filterW x y*Moment.base x y)) improve := by
  apply (((((((Moment.mono 0 2).scale (51/5000)).add
    ((Moment.mono 1 1).scale (-51/2500))).add
    (((Moment.mono 1 3).scale (473/2500)).add
    ((Moment.mono 1 5).scale (-357/1250)))).add
    ((((Moment.mono 2 0).scale (51/5000)).add
    ((Moment.mono 2 2).scale (-473/1250))).add
    (((Moment.mono 2 4).scale (1427/1250)).add
    ((Moment.mono 2 6).scale (-553/1250))))).add
    (((((Moment.mono 3 1).scale (473/2500)).add
    ((Moment.mono 3 3).scale (-214/125))).add
    (((Moment.mono 3 5).scale (7327/2500)).add
    ((Moment.mono 3 7).scale (-399/250)))).add
    ((((Moment.mono 4 2).scale (1427/1250)).add
    ((Moment.mono 4 4).scale (-6221/1250))).add
    (((Moment.mono 4 6).scale (31681/5000)).add
    ((Moment.mono 4 8).scale (-63/50)))))).add
    ((((((Moment.mono 5 1).scale (-357/1250)).add
    ((Moment.mono 5 3).scale (7327/2500))).add
    (((Moment.mono 5 5).scale (-23701/2500)).add
    ((Moment.mono 5 7).scale (906/125)))).add
    ((((Moment.mono 6 2).scale (-553/1250)).add
    ((Moment.mono 6 4).scale (31681/5000))).add
    (((Moment.mono 6 6).scale (-1497/125)).add
    ((Moment.mono 6 8).scale (72/25))))).add
    (((((Moment.mono 7 3).scale (-399/250)).add
    ((Moment.mono 7 5).scale (906/125))).add
    (((Moment.mono 7 7).scale (-144/25)).add
    ((Moment.mono 8 4).scale (-63/50)))).add
    ((Moment.mono 8 6).scale (72/25))))).congr
  · intro u v
    dsimp only [takeGrid,filterW,Moment.base,Moment.test]
    ring
  rw [m0_2,m1_1,m1_3,m1_5,m2_4,m2_6,m3_1,m3_3,m3_5,m3_7,m4_2,m4_4,m4_6,m4_8,m5_1,m5_3,m5_5,m5_7,m6_2,m6_4,m6_6,m6_8,m7_3,m7_5,m7_7,m8_4,m8_6,improve]
  ring

theorem improve_bound :
    52470878/1000000000 ≤ improve ∧ improve ≤ 52470996/1000000000 := by
  unfold improve
  constructor <;> linarith only [base00,base10,base11]

def second : ℝ := (-3586218263/129390625)*entry 0 0 + (38894783921858/479081728125)*entry 2 0 + (-128082260906371/2395408640625)*entry 2 2

set_option maxHeartbeats 5000000 in
theorem second_sum : Sums (takeGrid (fun x y => filterW x y*Moment.boost x y)) second := by
  apply ((((((((Moment.mono 0 2).scale (289/2500)).add
    ((Moment.mono 0 4).scale (-289/5000))).add
    (((Moment.mono 1 1).scale (-289/1250)).add
    ((Moment.mono 1 3).scale (1428/625)))).add
    ((((Moment.mono 1 5).scale (-21607/5000)).add
    ((Moment.mono 1 7).scale (2023/1250))).add
    (((Moment.mono 2 0).scale (289/2500)).add
    ((Moment.mono 2 2).scale (-2227/500))))).add
    (((((Moment.mono 2 4).scale (18719/1250)).add
    ((Moment.mono 2 6).scale (-2423/200))).add
    (((Moment.mono 2 8).scale (357/125)).add
    ((Moment.mono 3 1).scale (1428/625)))).add
    ((((Moment.mono 3 3).scale (-53269/2500)).add
    ((Moment.mono 3 5).scale (9109/250))).add
    (((Moment.mono 3 7).scale (-75721/5000)).add
    ((Moment.mono 3 9).scale (63/50)))))).add
    ((((((Moment.mono 4 0).scale (-289/5000)).add
    ((Moment.mono 4 2).scale (18719/1250))).add
    (((Moment.mono 4 4).scale (-129697/2500)).add
    ((Moment.mono 4 6).scale (106621/2500)))).add
    ((((Moment.mono 4 8).scale (-1266/125)).add
    ((Moment.mono 5 1).scale (-21607/5000))).add
    (((Moment.mono 5 3).scale (9109/250)).add
    ((Moment.mono 5 5).scale (-151801/2500))))).add
    (((((Moment.mono 5 7).scale (6189/250)).add
    ((Moment.mono 5 9).scale (-72/25))).add
    (((Moment.mono 6 2).scale (-2423/200)).add
    ((Moment.mono 6 4).scale (106621/2500)))).add
    ((((Moment.mono 6 6).scale (-3972/125)).add
    ((Moment.mono 6 8).scale (144/25))).add
    (((Moment.mono 7 1).scale (2023/1250)).add
    ((Moment.mono 7 3).scale (-75721/5000))))))).add
    (((((Moment.mono 7 5).scale (6189/250)).add
    ((Moment.mono 7 7).scale (-144/25))).add
    (((Moment.mono 8 2).scale (357/125)).add
    ((Moment.mono 8 4).scale (-1266/125)))).add
    ((((Moment.mono 8 6).scale (144/25)).add
    ((Moment.mono 9 3).scale (63/50))).add
    ((Moment.mono 9 5).scale (-72/25))))).congr
  · intro u v
    dsimp only [takeGrid,filterW,Moment.boost,Moment.test]
    ring
  rw [m0_2,m0_4,m1_1,m1_3,m1_5,m1_7,m2_4,m2_6,m2_8,m3_1,m3_3,m3_5,m3_7,m3_9,m4_0,m4_2,m4_4,m4_6,m4_8,m5_1,m5_3,m5_5,m5_7,m5_9,m6_2,m6_4,m6_6,m6_8,m7_1,m7_3,m7_5,m7_7,m8_2,m8_4,m8_6,m9_3,m9_5,second]
  ring

theorem second_bound :
    75385146/1000000000 ≤ second ∧ second ≤ 75385745/1000000000 := by
  unfold second
  constructor <;> linarith only [base00,base10,base11]

theorem totals : Totals filterW primary first side improve second :=
  ⟨primary_sum,first_sum,side_sum,improve_sum,second_sum⟩

end FrustratedXXZ.Packet
