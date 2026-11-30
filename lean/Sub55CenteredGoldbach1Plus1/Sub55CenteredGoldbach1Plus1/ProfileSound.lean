import Sub55CenteredGoldbach1Plus1.LevelSemantics

namespace Sub55CenteredGoldbach1Plus1.Levels

theorem every_profile_row (i : Nat) (hi : i<1339) :
    rowOK (20*i) time bands 0 (vectors[i]!)=true := by
  by_cases h0 : i<48
  · have a := p0 ⟨i-0,by omega⟩
    simpa only [show 0+(i-0)=i by omega] using a
  by_cases h48 : i<96
  · have a := p48 ⟨i-48,by omega⟩
    simpa only [show 48+(i-48)=i by omega] using a
  by_cases h96 : i<144
  · have a := p96 ⟨i-96,by omega⟩
    simpa only [show 96+(i-96)=i by omega] using a
  by_cases h144 : i<192
  · have a := p144 ⟨i-144,by omega⟩
    simpa only [show 144+(i-144)=i by omega] using a
  by_cases h192 : i<240
  · have a := p192 ⟨i-192,by omega⟩
    simpa only [show 192+(i-192)=i by omega] using a
  by_cases h240 : i<288
  · have a := p240 ⟨i-240,by omega⟩
    simpa only [show 240+(i-240)=i by omega] using a
  by_cases h288 : i<336
  · have a := p288 ⟨i-288,by omega⟩
    simpa only [show 288+(i-288)=i by omega] using a
  by_cases h336 : i<384
  · have a := p336 ⟨i-336,by omega⟩
    simpa only [show 336+(i-336)=i by omega] using a
  by_cases h384 : i<432
  · have a := p384 ⟨i-384,by omega⟩
    simpa only [show 384+(i-384)=i by omega] using a
  by_cases h432 : i<480
  · have a := p432 ⟨i-432,by omega⟩
    simpa only [show 432+(i-432)=i by omega] using a
  by_cases h480 : i<528
  · have a := p480 ⟨i-480,by omega⟩
    simpa only [show 480+(i-480)=i by omega] using a
  by_cases h528 : i<576
  · have a := p528 ⟨i-528,by omega⟩
    simpa only [show 528+(i-528)=i by omega] using a
  by_cases h576 : i<624
  · have a := p576 ⟨i-576,by omega⟩
    simpa only [show 576+(i-576)=i by omega] using a
  by_cases h624 : i<672
  · have a := p624 ⟨i-624,by omega⟩
    simpa only [show 624+(i-624)=i by omega] using a
  by_cases h672 : i<720
  · have a := p672 ⟨i-672,by omega⟩
    simpa only [show 672+(i-672)=i by omega] using a
  by_cases h720 : i<768
  · have a := p720 ⟨i-720,by omega⟩
    simpa only [show 720+(i-720)=i by omega] using a
  by_cases h768 : i<816
  · have a := p768 ⟨i-768,by omega⟩
    simpa only [show 768+(i-768)=i by omega] using a
  by_cases h816 : i<864
  · have a := p816 ⟨i-816,by omega⟩
    simpa only [show 816+(i-816)=i by omega] using a
  by_cases h864 : i<912
  · have a := p864 ⟨i-864,by omega⟩
    simpa only [show 864+(i-864)=i by omega] using a
  by_cases h912 : i<960
  · have a := p912 ⟨i-912,by omega⟩
    simpa only [show 912+(i-912)=i by omega] using a
  by_cases h960 : i<1008
  · have a := p960 ⟨i-960,by omega⟩
    simpa only [show 960+(i-960)=i by omega] using a
  by_cases h1008 : i<1056
  · have a := p1008 ⟨i-1008,by omega⟩
    simpa only [show 1008+(i-1008)=i by omega] using a
  by_cases h1056 : i<1104
  · have a := p1056 ⟨i-1056,by omega⟩
    simpa only [show 1056+(i-1056)=i by omega] using a
  by_cases h1104 : i<1152
  · have a := p1104 ⟨i-1104,by omega⟩
    simpa only [show 1104+(i-1104)=i by omega] using a
  by_cases h1152 : i<1200
  · have a := p1152 ⟨i-1152,by omega⟩
    simpa only [show 1152+(i-1152)=i by omega] using a
  by_cases h1200 : i<1248
  · have a := p1200 ⟨i-1200,by omega⟩
    simpa only [show 1200+(i-1200)=i by omega] using a
  by_cases h1248 : i<1296
  · have a := p1248 ⟨i-1248,by omega⟩
    simpa only [show 1248+(i-1248)=i by omega] using a
  have a := p1296 ⟨i-1296,by omega⟩
  simpa only [show 1296+(i-1296)=i by omega] using a

theorem row_budget {m τ bands blob j : Nat} (hj : j<bands)
    (row : rowOK m τ bands 0 blob=true) {r d : Rat} (dpos : 0≤d)
    (lo : ((j*step:Nat):Rat)≤r) (hi : r≤((min ((j+1)*step) τ:Nat):Rat))
    (large : ∀ k : Nat, 0<k → k≤12 →
      LevelBounds ((k:Rat)*(m:Rat)) (τ:Rat) r ((k:Rat)*d)) :
    (digit blob j:Rat)*r≤120000*d := by
  rcases checked_digit hj row with z|⟨k,hk,kk,p⟩
  · rw [z]; simp only [show ((0:Nat):Rat)=0 from rfl,Rat.zero_mul]
    exact Rat.mul_nonneg (by decide) dpos
  · simp only [Nat.zero_add] at p
    exact power_sound hk p lo hi (large k hk kk)

theorem combined_surplus {a b c d n j : Nat} (jpos : j<n)
    (cap : ∀ i, i<n → digit a i≤60000 ∧ digit b i≤60000 ∧ digit c i≤60000 ∧ digit d i≤60000)
    (ok : pass n (a+b+c+d)=true) {r A B C D : Rat} (rp : 0<r)
    (ha : (digit a j:Rat)*r≤120000*A) (hb : (digit b j:Rat)*r≤120000*B)
    (hc : (digit c j:Rat)*r≤120000*C) (hd : (digit d j:Rat)*r≤120000*D) :
    r<A+B+C+D := by
  have gain := Rat.natCast_lt_natCast.mpr (packed_surplus jpos cap ok)
  simp only [den,Rat.natCast_add,Rat.natCast_ofNat] at gain
  have surplus := Rat.mul_lt_mul_of_pos_right gain rp
  grind

end Sub55CenteredGoldbach1Plus1.Levels
