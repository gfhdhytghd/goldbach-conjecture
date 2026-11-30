import LogLevelGamma0Moment1Plus1.Input.Foundation.RamanujanArithmetic

namespace AN5.Gram
open TrackQ TrackQ.Dirichlet Lean.Grind
attribute [local instance] Semiring.natCast

def hit (d n : Nat) : Int := if d ∣ n then 1 else 0
def unit (u n : Nat) : Int := if n.Coprime u then 1 else 0
def col (p n : Nat) : Int := (p:Int)*hit p n-1

theorem prime_column {p : Nat} (hp : Prime p) (n : Nat) :
    ramInt p (n:Int) = col p n := by
  rw [ramInt_prime hp]
  simp only [Int.natCast_dvd_natCast]
  unfold col hit
  split <;> grind only

theorem even_column {p : Nat} (hp : Prime p) (odd : p.Coprime 2) (n : Nat) :
    ramInt p ((2*n:Nat):Int) = col p n := by
  rw [prime_column hp]
  have h : p ∣ 2*n ↔ p ∣ n :=
    ⟨fun h => odd.dvd_of_dvd_mul_left h,fun h => Nat.dvd_mul_left_of_dvd h 2⟩
  simp only [col,hit,h]

theorem units_even {t u : Nat} (ht : Nat.Coprime 2 t) (hu : Nat.Coprime 2 u) (n : Nat) :
    unit t (2*n)*unit u (2*n) = unit (t*u) n := by
  have a : (2*n).Coprime t ↔ n.Coprime t := Nat.coprime_mul_iff_left.trans (and_iff_right ht)
  have b : (2*n).Coprime u ↔ n.Coprime u := Nat.coprime_mul_iff_left.trans (and_iff_right hu)
  simp only [unit,a,b,Nat.coprime_mul_iff_right]
  by_cases ht' : n.Coprime t <;> by_cases hu' : n.Coprime u <;> grind only

theorem prefix_hits {d : Nat} (_hd : 0 < d) (K : Nat) :
    sum K (fun i => hit d (i+1)) = ((K/d:Nat):Int) := by
  induction K with
  | zero => simp [sum]
  | succ k ih =>
    rw [sum,ih]
    by_cases h : d ∣ k+1
    · rw [Nat.succ_div_of_dvd h]
      simp [hit,h]
    · rw [Nat.succ_div_of_not_dvd h]
      simp [hit,h]

theorem hit_product (d e n : Nat) : hit d n*hit e n = hit (d.lcm e) n := by
  simp only [hit,Nat.lcm_dvd_iff]
  split <;> split <;> simp_all

/-- Positive indices 1,...,K. Subtraction gives any interval of even targets. -/
def floorUnits (K u D : Nat) : Int :=
  divisorSum u fun j _ => moebius j*((K/(j.lcm D):Nat):Int)

theorem unit_prefix {u D : Nat} (hu : 0 < u) (hD : 0 < D) (K : Nat) :
    sum K (fun i => unit u (i+1)*hit D (i+1)) = floorUnits K u D := by
  let F := fun i j => if 0 < j ∧ j ∣ u then moebius j*hit (j.lcm D) (i+1) else 0
  calc
    _ = sum K (fun i => sum (u+1) (F i)) := by
      apply sum_congr
      intro i _
      unfold unit
      rw [unit_mask hu,divisorSum,← sum_scale_right]
      apply sum_congr
      intro j _
      unfold F
      rw [← hit_product]
      by_cases h : 0 < j ∧ j ∣ u <;> by_cases d : j ∣ i+1 <;> simp [h,d,hit,muR]
    _ = sum (u+1) (fun j => sum K fun i => F i j) := sum_swap .. 
    _ = _ := by
      unfold floorUnits divisorSum
      apply sum_congr
      intro j _
      by_cases h : 0 < j ∧ j ∣ u
      · simp only [F,h.1,h.2,and_self,ite_true,sum_scale,prefix_hits (Nat.lcm_pos h.1 hD)]
      · simp [F,h]

def bilinear (K u p q : Nat) : Int :=
  (p:Int)*q*floorUnits K u (p.lcm q) - p*floorUnits K u p -
    q*floorUnits K u q + floorUnits K u 1

theorem gram_prefix {u p q : Nat} (hu : 0 < u) (hp : 0 < p) (hq : 0 < q) (K : Nat) :
    sum K (fun i => unit u (i+1)*col p (i+1)*col q (i+1)) = bilinear K u p q := by
  unfold bilinear
  rw [← unit_prefix hu (Nat.lcm_pos hp hq),← unit_prefix hu hp,
      ← unit_prefix hu hq,← unit_prefix hu (by decide : 0 < 1)]
  rw [← sum_scale,← sum_scale,← sum_scale,← sum_sub,← sum_sub,← sum_add]
  apply sum_congr
  intro i _
  rw [← hit_product]
  simp only [col,hit,Nat.one_dvd,ite_true]
  grind only

/-- On an integral number of periods, count the units among multiples of D.
The arbitrary factor k includes the other prime when evaluating a Gram entry. -/
theorem period_hits {D : Nat} (hD : 0 < D) (u k : Nat) :
    sum (D*(u*k)) (fun n => unit u n*hit D n) =
      if D.Coprime u then (k:Int)*phi u else 0 := by
  calc
    _ = sum (D*(u*k)) (fun n => if D ∣ n then unit u n else 0) := by
      apply sum_congr
      intro n _
      simp only [hit]; split <;> grind only
    _ = sum (u*k) (fun j => unit u (D*j)) := sum_multiples hD _ _
    _ = _ := by
      by_cases h : D.Coprime u
      · rw [ite_eq_left h,sum_blocks,← sum_const]
        apply sum_congr
        intro j _
        unfold phi
        apply sum_congr
        intro n _
        simp [unit,Nat.coprime_mul_iff_left,h,Nat.Coprime,Nat.add_comm (u*j) n]
      · simp [unit,Nat.coprime_mul_iff_left,h]

theorem period_raw (K u p q : Nat) :
    sum K (fun n => unit u n*col p n*col q n) =
    (p:Int)*q*sum K (fun n => unit u n*hit (p.lcm q) n)
    - p*sum K (fun n => unit u n*hit p n) - q*sum K (fun n => unit u n*hit q n)
    + sum K (fun n => unit u n*hit 1 n) := by
  rw [← sum_scale,← sum_scale,← sum_scale,← sum_sub,← sum_sub,← sum_add]
  apply sum_congr
  intro n _
  rw [← hit_product]
  simp only [col,hit,Nat.one_dvd,ite_true]
  grind only

theorem off_diagonal {p q : Nat} (hp : 0 < p) (hq : 0 < q) (distinct : p.Coprime q)
    (u k : Nat) :
    sum (p*q*(u*k)) (fun n => unit u n*col p n*col q n) =
      if p.Coprime u ∨ q.Coprime u then 0 else (p:Int)*q*k*phi u := by
  rw [period_raw,show p.lcm q = p*q from by simpa only [show p.gcd q = 1 from distinct,Nat.one_mul] using Nat.gcd_mul_lcm p q,period_hits (Nat.mul_pos hp hq)]
  have P : p*q*(u*k) = p*(u*(q*k)) := by grind only
  have Q : p*q*(u*k) = q*(u*(p*k)) := by grind only
  have A : p*q*(u*k) = 1*(u*(p*q*k)) := by grind only
  rw [show sum (p*q*(u*k)) (fun n => unit u n*hit p n) = _ from P ▸ period_hits hp u (q*k),
      show sum (p*q*(u*k)) (fun n => unit u n*hit q n) = _ from Q ▸ period_hits hq u (p*k),
      show sum (p*q*(u*k)) (fun n => unit u n*hit 1 n) = _ from A ▸ period_hits (by decide) u (p*q*k)]
  simp only [Nat.coprime_mul_iff_left,Int.natCast_mul]
  by_cases a : p.Coprime u <;> by_cases b : q.Coprime u <;> simp [a,b] <;> grind only

theorem diagonal {p u : Nat} (hp : 0 < p) (fresh : p.Coprime u) (k : Nat) :
    sum (p*(u*k)) (fun n => unit u n*col p n*col p n) = (p:Int)*(p-1)*k*phi u := by
  rw [period_raw,Nat.lcm_self,period_hits hp,ite_eq_left fresh]
  have A : p*(u*k) = 1*(u*(p*k)) := by grind only
  rw [show sum (p*(u*k)) (fun n => unit u n*hit 1 n) = _ from A ▸ period_hits (by decide) u (p*k)]
  simp only [Int.natCast_mul]
  grind only

/-- Literal rational detector at the even target with the physical Ramanujan sum. -/
def physical (t p n : Nat) : Rat :=
  ((t:Rat)/(phi t:Rat))*((unit t (2*n):Int):Rat)*(ramInt p ((2*n:Nat):Int):Rat)

def scale (t u : Nat) : Rat := (t:Rat)/(phi t:Rat)*((u:Rat)/(phi u:Rat))

private theorem physical_entry {t u p q : Nat} (ht : Nat.Coprime 2 t) (hu : Nat.Coprime 2 u)
    (hp : Prime p) (hq : Prime q) (op : p.Coprime 2) (oq : q.Coprime 2) (n : Nat) :
    physical t p n*physical u q n =
      scale t u*((unit (t*u) n*col p n*col q n:Int):Rat) := by
  unfold physical scale
  rw [even_column hp op,even_column hq oq,← units_even ht hu]
  simp only [Ring.intCast_mul]
  grind only

theorem physical_gram {t u p q : Nat} (ht : Nat.Coprime 2 t) (hu : Nat.Coprime 2 u)
    (htpos : 0 < t) (hupos : 0 < u)
    (hp : Prime p) (hq : Prime q) (op : p.Coprime 2) (oq : q.Coprime 2) (K : Nat) :
    sum K (fun i => physical t p (i+1)*physical u q (i+1)) =
      scale t u*(bilinear K (t*u) p q:Rat) := by
  have P := hp.1
  have Q := hq.1
  rw [← gram_prefix (Nat.mul_pos htpos hupos) (by omega) (by omega),cast_sum,← sum_scale]
  exact sum_congr fun i _ => physical_entry ht hu hp hq op oq (i+1)

theorem physical_off {t u p q : Nat} (ht : Nat.Coprime 2 t) (hu : Nat.Coprime 2 u)
    (hp : Prime p) (hq : Prime q) (op : p.Coprime 2) (oq : q.Coprime 2)
    (different : p ≠ q) (k : Nat) :
    sum (p*q*(t*u*k)) (fun n => physical t p n*physical u q n) =
      scale t u*((if p.Coprime (t*u) ∨ q.Coprime (t*u) then 0 else
        (p:Int)*q*k*phi (t*u):Int):Rat) := by
  have P := hp.1
  have Q := hq.1
  rw [← off_diagonal (by omega) (by omega) (hp.coprime hq different),cast_sum,← sum_scale]
  exact sum_congr fun n _ => physical_entry ht hu hp hq op oq n

theorem physical_diagonal {t u p : Nat} (ht : Nat.Coprime 2 t) (hu : Nat.Coprime 2 u)
    (hp : Prime p) (op : p.Coprime 2) (fresh : p.Coprime (t*u)) (k : Nat) :
    sum (p*(t*u*k)) (fun n => physical t p n*physical u p n) =
      scale t u*(((p:Int)*(p-1)*k*phi (t*u):Int):Rat) := by
  have P := hp.1
  rw [← diagonal (by omega) fresh,cast_sum,← sum_scale]
  exact sum_congr fun n _ => physical_entry ht hu hp hp op op n

/-- Correlation of a single prime with the uncentered unit column. This is
the extra signed term when a fixed probe divides g/d. -/
theorem one_prime {p : Nat} (hp : 0 < p) (u k : Nat) :
    sum (p*(u*k)) (fun n => unit u n*col p n) =
      if p.Coprime u then 0 else -(p:Int)*k*phi u := by
  have row : sum (p*(u*k)) (fun n => unit u n*col p n) =
      p*sum (p*(u*k)) (fun n => unit u n*hit p n) -
        sum (p*(u*k)) (fun n => unit u n*hit 1 n) := by
    rw [← sum_scale,← sum_sub]
    apply sum_congr
    intro n _
    simp only [col,hit,Nat.one_dvd,ite_true]
    grind only
  have P : p*(u*k) = 1*(u*(p*k)) := by grind only
  rw [row,period_hits hp,
    show sum (p*(u*k)) (fun n => unit u n*hit 1 n) = _ from P ▸ period_hits (by decide) u (p*k)]
  by_cases h : p.Coprime u <;> simp [h] <;> grind only

end AN5.Gram
