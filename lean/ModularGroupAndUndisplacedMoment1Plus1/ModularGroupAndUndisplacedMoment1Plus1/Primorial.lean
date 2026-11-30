prelude
import ModularGroupAndUndisplacedMoment1Plus1.PrimeCount
import ModularGroupAndUndisplacedMoment1Plus1.Input.Foundation.Multiplicative
import ModularGroupAndUndisplacedMoment1Plus1.Input.Foundation.OrderedSums

namespace AQ5
open TrackQ TrackQ.Dirichlet Lean.Grind Dispersion Std
attribute [local instance] Semiring.natCast

/-- Positive ceiling square root, including the harmless default at zero. -/
def ceilRoot (d : Nat) := (d-1).sqrt+1
def halfWeight (d : Nat) : Rat := 1 / (ceilRoot d : Rat)
def divisorMass (N : Nat) : Rat := divisorSum N (fun d _ => halfWeight d)

private theorem ceil_spec {d k : Nat} (hd : 0<d) : ceilRoot d ≤ k ↔ d ≤ k*k := by
  have lo := Nat.sqrt_le (d-1)
  have hi := Nat.lt_succ_sqrt (d-1)
  change d-1 < ((d-1).sqrt+1)*((d-1).sqrt+1) at hi
  unfold ceilRoot
  constructor
  · intro h; have := Nat.mul_le_mul h h; omega
  · intro h; apply Classical.byContradiction; intro no
    have le : k ≤ (d-1).sqrt := by omega
    have := Nat.mul_le_mul le le; omega

private theorem wt_pos (d : Nat) : 0 < halfWeight d := by
  have h : (0:Rat) < ceilRoot d := Rat.natCast_pos.mpr (Nat.succ_pos _)
  simpa [halfWeight,Rat.div_def] using (Rat.inv_pos.mpr h)

private theorem inv_compare {a b : Rat} (ha : 0<a) (hab : a≤b) : 1/b ≤ 1/a := by
  have hb : 0<b := Std.lt_of_lt_of_le ha hab
  apply Rat.le_of_mul_le_mul_right (c:=a*b) _ (Rat.mul_pos ha hb)
  have x := Rat.mul_inv_cancel a (Rat.ne_of_gt ha)
  have y := Rat.mul_inv_cancel b (Rat.ne_of_gt hb)
  simp only [Rat.div_def,Rat.one_mul]
  rw [show b⁻¹*(a*b)=a*(b*b⁻¹) by grind only,show a⁻¹*(a*b)=b*(a*a⁻¹) by grind only,x,y]
  simpa

private theorem wt_mul {a b : Nat} (ha : 0<a) (hb : 0<b) :
    halfWeight a * halfWeight b ≤ halfWeight (a*b) := by
  have a2 := (ceil_spec ha).mp (Nat.le_refl (ceilRoot a))
  have b2 := (ceil_spec hb).mp (Nat.le_refl (ceilRoot b))
  have h := Nat.mul_le_mul a2 b2
  have c := (ceil_spec (Nat.mul_pos ha hb) (k:=ceilRoot a*ceilRoot b)).mpr (by grind only)
  have q := inv_compare (a:=(ceilRoot (a*b):Rat)) (b:=((ceilRoot a*ceilRoot b:Nat):Rat))
    (Rat.natCast_pos.mpr (Nat.succ_pos _)) (Rat.natCast_le_natCast.mpr c)
  unfold halfWeight
  simpa [Rat.natCast_mul,Rat.div_def,Rat.inv_mul_rev,Rat.mul_comm] using q

private theorem prime_product (ps : List Nat) (nd : ps.Nodup)
    (good : ∀ p∈ps, Prime p) {K : Nat} (hpK : ∀ p∈ps, p≤K*K) (hK : 0<K) :
    (1+1/(K:Rat))^ps.length ≤ divisorMass ps.prod := by
  induction ps with
  | nil => simp only [List.length_nil,Rat.pow_zero,List.prod_nil]; decide +kernel
  | cons p ps ih =>
    have hp := good p (List.mem_cons_self ..)
    have pp : 0<p := by have := hp.1; omega
    have gs q (h : q ∈ ps) := good q (List.mem_cons_of_mem p h)
    have tail := ih (List.nodup_cons.mp nd).2 gs (fun q h => hpK q (List.mem_cons_of_mem p h))
    have np := (prod_bounds ps 1 (K*K) (fun q hq => ⟨by have := (gs q hq).1; omega,
      hpK q (List.mem_cons_of_mem p hq)⟩)).1
    simp only [Nat.one_pow] at np
    have cp : p.Coprime ps.prod := by
      have allq (q) (hq : q ∈ ps) := hp.coprime (gs q hq) (fun eq => (List.nodup_cons.mp nd).1 (eq ▸ hq))
      clear tail ih hpK gs good nd np
      induction ps with
      | nil => simp
      | cons q qs h =>
        apply Nat.coprime_mul_iff_right.mpr
        exact ⟨allq q (List.mem_cons_self ..),h (fun t ht => allq t (List.mem_cons_of_mem q ht))⟩
    have split := divisor_product (R:=Rat) pp np cp (fun a _ => halfWeight a)
    have localSum : divisorMass p = 1+halfWeight p := by
      unfold divisorMass divisorSum
      have f := sum_single (p+1) 1 (1:Rat)
      have g := sum_single (p+1) p (halfWeight p)
      rw [ite_eq_left (by omega)] at f
      rw [ite_eq_left (by omega)] at g
      rw [← f,← g,← sum_add]
      apply sum_congr
      intro d hd
      by_cases e : d=1
      · subst d; simp [show 1≠p by have := hp.1; omega]; decide +kernel
      by_cases t : d=p
      · subst d; simp [e,pp,Rat.zero_add]
      have no : ¬ d∣p := fun div => (hp.divisors div).elim e t
      simp [no,e,t,Rat.zero_add]
    have massProd : divisorMass p * divisorMass ps.prod ≤ divisorMass (p*ps.prod) := by
      unfold divisorMass
      rw [split,← divisor_tensor]
      unfold divisorSum
      apply sum_mono
      intro a _
      split <;> rename_i h
      · apply sum_mono
        intro b _
        split <;> first | apply wt_mul h.1 ‹0<b ∧ _›.1 | exact Rat.le_refl
      · exact Rat.le_refl
    have fac := inv_compare (Rat.natCast_pos.mpr (Nat.succ_pos (p-1).sqrt))
      (Rat.natCast_le_natCast.mpr ((ceil_spec pp).mpr (hpK p (List.mem_cons_self ..))))
    change 1/(K:Rat) ≤ halfWeight p at fac
    have hkq : 0<(K:Rat) := Rat.natCast_pos.mpr hK
    have base : 0≤1+1/(K:Rat) := by have := Rat.inv_pos.mpr hkq; simp [Rat.div_def]; grind only
    have step := Rat.mul_le_mul_of_nonneg_left tail base
    have tailpos := Rat.le_trans (Rat.pow_nonneg (n:=ps.length) base) tail
    have step2 := Rat.mul_le_mul_of_nonneg_right (show 1+1/(K:Rat) ≤ 1+halfWeight p by grind only) tailpos
    simp only [List.length_cons,List.prod_cons,Rat.pow_succ,localSum] at *
    grind only

private theorem mass_mono {m n : Nat} (hm : 0<m) (hn : 0<n) (hd : m∣n) :
    divisorMass m ≤ divisorMass n := by
  unfold divisorMass divisorSum
  rw [← sum_extend (m:=m+1) (n:=n+1) (fun d => if 0<d ∧ d∣m then halfWeight d else 0)
    (by have := Nat.le_of_dvd hn hd; omega) (fun i hi _ => ite_eq_right
      (fun ⟨_,di⟩ => by have := Nat.le_of_dvd hm di; omega))]
  apply sum_mono
  intro d _
  by_cases h : 0<d ∧ d∣m
  · simp [h, Nat.dvd_trans h.2 hd]
  · rw [ite_eq_right h]; split <;> first | exact Rat.le_of_lt (wt_pos _) | exact Rat.le_refl

private theorem bern (K : Nat) (hK : 0<K) : (2:Rat) ≤ (1+1/(K:Rat))^K := by
  let x := (1:Rat)/K
  have hx : 0≤x := by
    have := Rat.inv_pos.mpr (Rat.natCast_pos.mpr hK); simpa [x,Rat.div_def] using Rat.le_of_lt this
  have line (j : Nat) : 1+(j:Rat)*x ≤ (1+x)^j := by
    induction j with
    | zero => simp; grind only
    | succ j ih =>
      have s := Rat.mul_le_mul_of_nonneg_right ih (show 0≤1+x by grind only)
      have t := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a:=j)) hx) hx
      rw [Rat.pow_succ]; simp only [Semiring.natCast_succ]; grind only
  have kx : (K:Rat)*x = 1 := by
    simp [x,Rat.div_def,Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr hK))]
  have b := line K; rw [kx] at b; change (2:Rat) ≤ (1+x)^K; grind only

private theorem square_dyad (t : Nat) : (t+1)*(t+1) ≤ 16*2^t := by
  cases t with
  | zero => decide
  | succ t => cases t with
    | zero => decide
    | succ t =>
      induction t with
      | zero => decide
      | succ t ih =>
        have step := Nat.mul_le_mul_left 2 ih
        rw [Nat.pow_succ 2 (t+1+1)]
        have poly : (t+4)*(t+4) ≤ 2*((t+3)*(t+3)) := by grind only
        grind only

private theorem power_base {a b : Rat} (ha : 0≤a) (le : a≤b) (n : Nat) : a^n ≤ b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih ha)
      (Rat.mul_le_mul_of_nonneg_left le (Rat.pow_nonneg (Rat.le_trans ha le)))

private theorem power_exp {a : Rat} (ha : 1≤a) {i j : Nat} (le : i≤j) : a^i ≤ a^j := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction r with
  | zero => exact Rat.le_refl
  | succ r ih =>
    have h := Rat.mul_le_mul_of_nonneg_left ha (Rat.pow_nonneg (n:=i+r) (by grind only : 0≤a))
    change a^i ≤ a^((i+r)+1)
    rw [Rat.pow_succ]; grind only

/-- Dyadic form of the primorial obstruction. All quantities in the
conclusion are explicit rational or natural numbers, including the divisor sum. -/
private theorem primorial_certificate {z : Nat} (hz : 2≤z) :
    (2:Rat)^( (target z).log2.sqrt / (16*((target z).log2.log2+6)) - 1)
      ≤ divisorMass (target z) ∧ z ≤ 256*(target z).log2^2 := by
  let k := (primes z).length
  let h := z.log2+1
  let K := ceilRoot z
  let X := (target z).log2
  let j := k/K
  have kpos : 0<k := List.length_pos_of_mem ((mem_primes (p:=2)).mpr ⟨by decide,hz⟩)
  have Kpos : 0<K := Nat.succ_pos _
  have zK : z ≤ K*K := (ceil_spec (by omega : 0<z)).mp (Nat.le_refl K)
  have prices := prod_bounds (primes z) 2 z (fun p hp => ⟨(mem_primes.mp hp).1.1,(mem_primes.mp hp).2⟩)
  have prodPos := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) prices.1
  have Npos : 0<target z := Nat.mul_pos (by decide) prodPos
  have kX : k≤X := (Nat.le_log2 (Nat.ne_of_gt Npos)).2
    (Nat.le_trans prices.1 (Nat.le_mul_of_pos_left _ (by decide : 0<2)))
  have Xup : X≤1+k*h := by
    have bound := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_log2_self (n:=z))) k
    have top : target z ≤ 2^(1+k*h) := by
      rw [Nat.add_comm 1,Nat.pow_succ,Nat.mul_comm k h,Nat.pow_mul]
      exact Nat.le_trans (Nat.mul_le_mul_left 2 prices.2) (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right 2 bound)
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_trans (Nat.log2_self_le (Nat.ne_of_gt Npos)) top)
  have zk : z ≤ 4*k*h := count_lower hz
  have hsq : h*h ≤ 16*z := Nat.le_trans (square_dyad _) (Nat.mul_le_mul_left 16 (Nat.log2_self_le (by omega)))
  have h64 : h ≤ 64*k := by
    apply Nat.le_of_mul_le_mul_right (c:=h)
    · have := Nat.mul_le_mul_left 16 zk; grind only
    · exact Nat.succ_pos _
  have hlog : h ≤ 2*(X.log2+6) := by
    have zk2 := Nat.le_trans zk (Nat.mul_le_mul_left (4*k) h64)
    have ke : k < 2^(X.log2+1) := Nat.lt_of_le_of_lt kX Nat.lt_log2_self
    have sq := Nat.mul_self_lt_mul_self ke
    have tt : z < 2^(2*(X.log2+6)) := by
      rw [show 2*(X.log2+6) = (X.log2+1)+(X.log2+1)+10 by omega,Nat.pow_add,Nat.pow_add]
      have mult := Nat.mul_lt_mul_of_pos_left sq (show 0<256 by decide)
      change z < (2^(X.log2+1)*2^(X.log2+1))*1024
      grind only
    have low := Nat.log2_self_le (n:=z) (by omega)
    have idx := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (Nat.lt_of_le_of_lt low tt)
    dsimp [h]; omega
  have Ksq : K*K ≤ 4*z := by
    have lo := Nat.sqrt_le (z-1)
    have rootpos : 0<(z-1).sqrt := by
      have := Nat.lt_succ_sqrt (z-1)
      apply Classical.byContradiction; intro neg
      have zero : (z-1).sqrt=0 := by omega
      simp [zero] at this; omega
    have b : (z-1).sqrt+1 ≤ 2*(z-1).sqrt := by omega
    have sq := Nat.mul_le_mul b b
    dsimp [K,ceilRoot]; grind only
  have hpos : 0<h := Nat.succ_pos _
  have kh := Nat.mul_pos kpos hpos
  have scaled : X*(K*K) ≤ (8*k*h)*(8*k*h) := by
    have small : X ≤ 2*(k*h) := by omega
    have s := Nat.mul_le_mul small (Nat.le_trans Ksq (Nat.mul_le_mul_left 4 zk))
    grind only
  have rootBound : X.sqrt*K ≤ 8*k*h := by
    have s := Nat.mul_le_mul_right (K*K) (Nat.sqrt_le X)
    apply Classical.byContradiction; intro neg
    have gt : 8*k*h < X.sqrt*K := by omega
    have sq := Nat.mul_self_lt_mul_self gt
    grind only
  have kstep : k ≤ (j+1)*K := by simpa [j,Nat.mul_comm] using Nat.le_of_lt (Nat.lt_mul_div_succ k Kpos)
  have r1 : X.sqrt ≤ 8*(j+1)*h := by
    apply Nat.le_of_mul_le_mul_right (c:=K) _ Kpos
    have s := Nat.mul_le_mul_right h (Nat.mul_le_mul_left 8 kstep); grind only
  have r2 : X.sqrt ≤ (16*(X.log2+6))*(j+1) := by
    have s := Nat.mul_le_mul_left (8*(j+1)) hlog; grind only
  have index : X.sqrt / (16*(X.log2+6)) - 1 ≤ j := by
    have s := Nat.div_le_div_right (c:=16*(X.log2+6)) r2
    have den : 0 < 16*(X.log2+6) := by omega
    have bd : X.sqrt/(16*(X.log2+6)) ≤ j+1 := by simpa only [Nat.mul_div_cancel_left _ den] using s
    exact Nat.sub_le_of_le_add (by omega : X.sqrt/(16*(X.log2+6)) ≤ j+1)
  have pw := prime_product (primes z) ((List.nodup_range).filter _)
    (fun p hp => (mem_primes.mp hp).1) (K:=K) (fun p hp => Nat.le_trans (mem_primes.mp hp).2 zK) Kpos
  have major := mass_mono prodPos Npos (Nat.dvd_mul_left _ 2)
  have hkq : 0 < (K:Rat) := Rat.natCast_pos.mpr Kpos
  have base : 1≤1+1/(K:Rat) := by have := Rat.inv_pos.mpr hkq; simp [Rat.div_def]; grind only
  have bp := power_base (by decide +kernel : (0:Rat)≤2) (bern K Kpos) j
  have powAdd (a : Rat) (u t : Nat) : a^(u+t)=a^u*a^t := by
    induction t with
    | zero => simp [Rat.mul_one]
    | succ t ih =>
      change a^((u+t)+1)=a^u*a^(t+1)
      rw [Rat.pow_succ,Rat.pow_succ,ih]; grind only
  have powMul (a : Rat) (u t : Nat) : (a^u)^t=a^(u*t) := by
    induction t with
    | zero => simp
    | succ t ih => rw [Rat.pow_succ,ih,Nat.mul_succ,powAdd]
  rw [powMul] at bp
  have rem := Nat.div_mul_le_self k K
  have exp : K*j ≤ k := by simpa [j,Nat.mul_comm] using rem
  constructor
  · exact Rat.le_trans (power_exp (by decide +kernel : (1:Rat)≤2) index)
      (Rat.le_trans bp (Rat.le_trans (power_exp base exp) (Rat.le_trans pw major)))
  · have hh := Nat.mul_le_mul_left (4*k) h64
    have ss := Nat.mul_le_mul kX kX
    change z ≤ 256*X^2
    grind only

theorem primorial_obstruction {z : Nat} (hz : 2≤z) :
    (2:Rat)^((target z).log2.sqrt / (16*((target z).log2.log2+6)) - 1)
      ≤ divisorMass (target z) := (primorial_certificate hz).1

private theorem index_dominates (B C X : Nat) (pos : 0<X)
    (large : 224*(8*B+C+1) ≤ X.log2/8+1) :
    C*X^B ≤ 2^(X.sqrt/(16*(X.log2+6))-1) := by
  let H := X.log2
  let k := H/8
  let n := k+1
  have np : 0<n := Nat.succ_pos _
  have hn : n≤2^k := Nat.lt_two_pow_self
  have six : n^6≤X := calc
    n^6 ≤ (2^k)^6 := Nat.pow_le_pow_left hn 6
    _ = 2^(k*6) := (Nat.pow_mul ..).symm
    _ ≤ 2^H := Nat.pow_le_pow_of_le (by decide) (by dsimp [k]; omega)
    _ ≤ X := Nat.log2_self_le (Nat.ne_of_gt pos)
  have cube : n^3 ≤ X.sqrt := by
    apply Classical.byContradiction; intro neg
    have h : X.sqrt+1≤n^3 := by omega
    have s := Nat.mul_le_mul h h
    have t := Nat.lt_succ_sqrt X
    grind only
  have h1 : H+1≤8*n := by dsimp [n,k]; omega
  have h2 : 16*(H+6)≤224*n := by omega
  have c1 := Nat.mul_le_mul_left B h1
  have c2 := Nat.le_mul_of_pos_right (C+1) np
  have top : B*(H+1)+C+1 ≤ (8*B+C+1)*n := by grind only
  have step := Nat.mul_le_mul top h2
  have big : 224*(8*B+C+1) ≤ n := large
  have cap := Nat.mul_le_mul_right (n*n) big
  have idx := (Nat.le_div_iff_mul_le (by omega : 0<16*(H+6))).2
    (by grind only : (B*(H+1)+C+1)*(16*(H+6))≤X.sqrt)
  have upper := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_log2_self (n:=X))) B
  have lower := Nat.mul_le_mul (Nat.le_of_lt (Nat.lt_two_pow_self (n:=C))) upper
  change C*X^B ≤ 2^(X.sqrt/(16*(H+6))-1)
  apply Nat.le_trans lower
  change 2^C*(2^(H+1))^B ≤ _
  rw [← Nat.pow_mul, ← Nat.pow_add]
  exact Nat.pow_le_pow_of_le (by decide) (by rw [Nat.mul_comm (H+1) B]; omega)

/-- Every polynomial in the binary logarithm is eventually bounded by
the explicit rational divisor mass on *every* sufficiently large primorial. -/
theorem primorial_beats_log_powers (B C : Nat) :
    ∃ z₀, ∀ z ≥ z₀,
      ((C*((target z).log2)^B : Nat) : Rat) ≤ divisorMass (target z) := by
  let T := 224*(8*B+C+1)
  let bound := 2^(8*T)
  refine ⟨256*bound^2+2,fun z hz => ?_⟩
  have h2 : 2≤z := by omega
  have cert := primorial_certificate h2
  let X := (target z).log2
  have large : bound≤X := by
    apply Classical.byContradiction; intro neg
    have le : X≤bound := by omega
    have s := Nat.pow_le_pow_left le 2
    have zsmall : z≤256*X^2 := cert.2
    omega
  have xp := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) large
  have hl := (Nat.le_log2 (Nat.ne_of_gt xp)).2 large
  change 8*T ≤ X.log2 at hl
  have proof := index_dominates B C X xp (by change T ≤ X.log2/8+1; omega)
  apply Rat.le_trans _ cert.1
  exact_mod_cast proof

/-- Interpret the unconditional rational certificate in any ordered field
containing the rationals and the positive reciprocal square roots in question.
Only the algebraic semantics of the inclusion and the weights are supplied. -/
theorem primorial_half_power {R : Type} [Field R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    (ι : Rat → R) (zero : ι 0=0) (one : ι 1=1)
    (add : ∀ a b, ι (a+b)=ι a+ι b) (mul : ∀ a b, ι (a*b)=ι a*ι b)
    (strict : ∀ {a b}, a<b → ι a<ι b)
    (w : Nat → R) (positive : ∀ d, 0<d → 0≤w d)
    (root : ∀ d : Nat, 0<d → ι (d:Rat)*(w d)^2=1) {z : Nat} (hz : 2≤z) :
    ι ((2:Rat)^((target z).log2.sqrt / (16*((target z).log2.log2+6)) - 1))
      ≤ divisorSum (target z) (fun d _ => w d) := by
  have mono {a b : Rat} (h : a≤b) : ι a≤ι b := by
    by_cases e : a=b
    · rw [e]; exact Std.le_refl _
    · exact Std.le_of_lt (strict (Rat.lt_of_le_of_ne h e))
  have lift (k : Nat) (f : Nat → Rat) : ι (sum k f)=sum k (fun n => ι (f n)) := by
    induction k with
    | zero => exact zero
    | succ k ih => change ι (sum k f+f k)=_; rw [add,ih]; rfl
  apply Std.le_trans (mono (primorial_obstruction hz))
  unfold divisorMass divisorSum
  rw [lift]
  apply sum_mono
  intro d _
  split <;> rename_i hd
  · change ι (halfWeight d) ≤ w d
    have sq := (ceil_spec hd.1).mp (Nat.le_refl (ceilRoot d))
    have cs : (d:Rat) ≤ (ceilRoot d:Rat)*(ceilRoot d:Rat) := by exact_mod_cast sq
    have cpos : (0:Rat)<ceilRoot d := Rat.natCast_pos.mpr (Nat.succ_pos (d-1).sqrt)
    have cancel : (ceilRoot d:Rat)*halfWeight d=1 := by
      simp [halfWeight,Rat.div_def,Rat.mul_inv_cancel _ (Rat.ne_of_gt cpos)]
    have q := Rat.mul_le_mul_of_nonneg_right cs (Rat.pow_nonneg (n:=2) (Rat.le_of_lt (wt_pos d)))
    have small : (d:Rat)*(halfWeight d*halfWeight d) ≤ 1 := by
      have sqc := congrArg (fun t : Rat => t*t) cancel; grind only
    have inField := mono small
    rw [mul,mul,one] at inField
    have dp : 0<ι (d:Rat) := by rw [← zero]; exact strict (Rat.natCast_pos.mpr hd.1)
    have hp : 0<ι (halfWeight d) := by rw [← zero]; exact strict (wt_pos d)
    have wp := positive d hd.1
    have identity := root d hd.1
    apply Classical.byContradiction; intro no
    have lt : w d < ι (halfWeight d) := by grind only
    have lo := OrderedRing.mul_le_mul_of_nonneg_left (Std.le_of_lt lt) wp
    have hi := OrderedRing.mul_lt_mul_of_pos_right lt hp
    have bad := OrderedRing.mul_lt_mul_of_pos_left (Std.lt_of_le_of_lt lo hi) dp
    grind only
  · rw [zero]; exact Std.le_refl _

end AQ5
