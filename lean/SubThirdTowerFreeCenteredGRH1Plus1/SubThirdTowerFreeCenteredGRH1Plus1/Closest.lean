import SubThirdTowerFreeCenteredGRH1Plus1.Benchmarks

namespace SubThird.Closest
open Bench
def offset (t : Target) : Nat := N t/2-p t

private theorem trial_of_prime {n : Nat} (hn : Nat.Prime n) : trialPrime n=true := by
  have hn2 := hn.1
  have small : n.sqrt<n := by
    have h := Nat.sqrt_le n
    have prod := Nat.mul_le_mul_left n (show 2≤n by omega)
    apply Classical.byContradiction; intro neg
    have bad : n≤n.sqrt := by omega
    have h' := Nat.mul_le_mul bad bad
    omega
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hn2,?_⟩
  intro d hd
  have dlt : d<n := by have := List.mem_range.mp hd; omega
  by_cases low : d<2
  · simp [low]
  · have nz : n%d≠0 := by
      intro h
      rcases hn.2 d (Nat.dvd_of_mod_eq_zero h) with a|b <;> omega
    simp [nz]

theorem witness (t : Target) :
    Nat.Prime (p t) ∧ Nat.Prime (q t) ∧ p t≠q t ∧ p t+q t=N t ∧
      Blocks.Inside (N t) (offset t) (p t) ∧ Blocks.Inside (N t) (offset t) (q t) := by
  obtain ⟨hp,hq,eq,lt,_⟩ := pair t
  refine ⟨hp,hq,by omega,eq,?_⟩
  cases t <;> decide +kernel

theorem minimal (t : Target) {a b H : Nat} (ha : Nat.Prime a) (hb : Nat.Prime b)
    (sum : a+b=N t) (lt : a<b) (inside : Blocks.Inside (N t) H a) : offset t≤H := by
  have even : N t=2*(N t/2) := by cases t <;> decide +kernel
  let c := N t/2
  have eq : N t=2*c := even
  let d := c-a
  have dpos : 0<d := by dsimp [d]; omega
  have ea : c-d=a := by dsimp [d]; omega
  have eb : c+d=b := by dsimp [d]; omega
  have bound : d≤H := by unfold Blocks.Inside at inside; dsimp [d]; omega
  have tab : ((List.range (offset t)).all fun v =>
      v==0 || !(trialPrime (N t/2-v) && trialPrime (N t/2+v)))=true := by
    cases t <;> decide +kernel
  by_cases h : d<offset t
  · have test := List.all_eq_true.mp tab d (List.mem_range.mpr h)
    change (d==0 || !(trialPrime (c-d) && trialPrime (c+d)))=true at test
    simp [ea,eb,trial_of_prime ha,trial_of_prime hb,show d≠0 by omega] at test
  · omega

theorem power_seventeen : Nat.Prime 65521 ∧ Nat.Prime 65551 ∧
    65521≠65551 ∧ 65521+65551=2^17 ∧ offset .n131072=15 :=
  ⟨(witness .n131072).1,(witness .n131072).2.1,by decide +kernel⟩

theorem no_interior_at_fifteen {a b : Nat} (ha : Nat.Prime a) (hb : Nat.Prime b)
    (sum : a+b=131072) (ne : a≠b) :
    ¬(131072<2*a+30 ∧ 2*a<131072+30) := by
  intro inner
  have hA : Blocks.Inside (N .n131072) 14 a := by
    change 131072≤2*a+28 ∧ 2*a≤131072+28
    omega
  have hB := (Blocks.partner_inside (N:=131072) (H:=14) sum).mp hA
  have limit : ¬offset .n131072≤14 := by decide +kernel
  by_cases h : a<b
  · exact limit (minimal .n131072 ha hb sum h hA)
  · have rev : b+a=N .n131072 := by change b+a=131072; omega
    exact limit (minimal .n131072 hb ha rev (by omega) hB)

theorem power_eighteen : Nat.Prime 130973 ∧ Nat.Prime 131171 ∧
    130973<131171 ∧ 130973+131171=2^18 ∧ offset .n262144=99 :=
  ⟨(witness .n262144).1,(witness .n262144).2.1,by decide +kernel⟩

theorem composite_center : Nat.Prime 104827 ∧ Nat.Prime 105173 ∧
    104827<105173 ∧ 104827+105173=210000 ∧ offset .n210000=173 :=
  ⟨(witness .n210000).1,(witness .n210000).2.1,by decide +kernel⟩

end SubThird.Closest
