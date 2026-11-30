import LiLiuSubspaceProjection1Plus1.Sieve.Goldbach

namespace Window.Sieve
open Mask

theorem Prime.ordinary {p : Nat} (hp : Prime p) : Nat.Prime p := by
  refine ⟨hp.1,fun d dv => ?_⟩
  have bd := Nat.le_of_dvd (show 0<p by have := hp.1; omega) dv
  by_cases eq : d=p
  · exact .inr eq
  · exact .inl (hp.2 ⟨d,by omega⟩ dv)

private theorem unsifted {N n : Nat} (s : List Site) (bad : flags N s n ≠ empty s) :
    ∃ p∈s, hit N p.prime n=true := by
  induction s with
  | nil => exact (bad rfl).elim
  | cons p s ih =>
    by_cases ph : hit N p.prime n=true
    · exact ⟨p,by simp,ph⟩
    · have sub : flags N s n≠empty s := by
        intro h; apply bad; simp [flags,empty,ph,h]
      obtain ⟨q,m,h⟩ := ih sub
      exact ⟨q,by simp [m],h⟩

def smallPowers (D E : Nat) := (first D).flatMap fun p => (first E).map (p^·)

private theorem small_length (D E : Nat) : (smallPowers D E).length=D*E := by
  have eq (l : List Nat) : (l.map (fun _ => E)).sum=l.length*E := by
    induction l with | nil => simp | cons a l ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  simp [smallPowers,first,List.length_flatMap,eq]

private theorem small_of_hit {N n D p : Nat} (le : n≤N)
    (hp : Nat.Prime p) (pd : p≤D) (div : p∣n) (nz : 0<mangoldtBase N n) :
    n∈smallPowers D N.log2 := by
  obtain ⟨_,pq,e,ep,val⟩ := (mangoldtBase_spec nz).mp rfl
  obtain eql := prime_divisor_of_power hp pq (val ▸ div)
  have val' : n=p^e := by simpa [eql] using val
  have nn : 0<N := by have := Nat.pow_pos (n:=e) (show 0<p by have := hp.1; omega); omega
  have eb := (Nat.le_log2 (by omega : N≠0)).mpr (Nat.le_trans (Nat.pow_le_pow_left hp.1 e) (val' ▸ le))
  have mb : p∈first D := List.mem_range'_1.mpr (by have := hp.1; omega)
  have me : e∈first N.log2 := List.mem_range'_1.mpr (by omega)
  exact List.mem_flatMap.mpr ⟨p,mb,List.mem_map.mpr ⟨e,me,val'.symm⟩⟩

def pairs (N : Nat) := (List.range N).filter fun n =>
  decide (0<mangoldtBase N n ∧ 0<mangoldtBase N (N-n))

def scalarCorrelation (N : Nat) (logs : Nat→Rat) :=
  totalOn (pairs N) (fun n => logs (mangoldtBase N n)*logs (mangoldtBase N (N-n)))

/-- Number of ordered nonzero unit-restricted von Mangoldt pair weights. -/
theorem pair_count (N D : Nat) (even : 2∣N) :
    (pairs N).length ≤ siftCount N N (primeSites N D even)+2*(D*N.log2) := by
  let s := primeSites N D even
  let powers := smallPowers D N.log2
  let kept := (List.range N).filter (fun n => decide (flags N s n=empty s))
  have sub : pairs N ⊆ kept ++ powers ++ powers.map (N-·) := by
    intro n hn
    have mem := List.mem_filter.mp hn
    have nr := List.mem_range.mp mem.1
    have nonzero : 0<mangoldtBase N n ∧ 0<mangoldtBase N (N-n) := of_decide_eq_true mem.2
    by_cases good : flags N s n=empty s
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mpr ⟨mem.1,by simp [good]⟩))
    obtain ⟨p,ps,ph⟩ := unsifted s good
    have pm : p.prime∈s.map Site.prime := List.mem_map.mpr ⟨p,ps,rfl⟩
    change p.prime∈(sitesFrom N even _).map Site.prime at pm
    rw [site_primes] at pm
    have pd : p.prime≤D := by have := List.mem_range.mp (List.mem_filter.mp pm).1; omega
    rcases (show n%p.prime=0 ∨ n%p.prime=N%p.prime from of_decide_eq_true ph) with ha | hb
    · exact List.mem_append_left _ (List.mem_append_right _
        (small_of_hit (by omega) p.isPrime.ordinary pd (Nat.dvd_of_mod_eq_zero ha) nonzero.1))
    · have sm := small_of_hit (Nat.sub_le N n) p.isPrime.ordinary pd (dvd_gap (by omega) hb) nonzero.2
      exact List.mem_append_right _ (List.mem_map.mpr ⟨N-n,sm,by omega⟩)
  have dis : (pairs N).Nodup := List.filter_sublist.nodup List.nodup_range
  have count := dis.length_le_of_subset sub
  have kl : kept.length=siftCount N N s := List.countP_eq_length_filter.symm
  simp only [List.length_append,List.length_map,kl,powers,small_length] at count
  change (pairs N).length≤siftCount N N s+2*(D*N.log2)
  omega

private theorem log_cost {N n : Nat} (nr : n≤N) (nz : 0<mangoldtBase N n)
    (logs : Nat→Rat) {L : Rat} (range : ∀ p, Nat.Prime p → p≤N → 0≤logs p ∧ logs p≤L) :
    0≤logs (mangoldtBase N n) ∧ logs (mangoldtBase N n)≤L := by
  obtain ⟨_,pp,e,ep,val⟩ := (mangoldtBase_spec nz).mp rfl
  have bd := Nat.pow_le_pow_right (n:=mangoldtBase N n) nz ep
  simp only [Nat.pow_one,←val] at bd
  exact range _ pp (Nat.le_trans bd nr)

theorem scalar_sieve (N D R : Nat) (even : 2∣N) (hr : 0<R) (rd : R*R≤D)
    (logs : Nat→Rat) {L : Rat} (range : ∀ p, Nat.Prime p → p≤N → 0≤logs p ∧ logs p≤L) :
    scalarCorrelation N logs ≤ L^2*((N:Rat)*correction N (primeSites N D even)/(harmonic R)^2
       +(D:Rat)^4+2*(D:Rat)*N.log2) := by
  let xs := pairs N
  have nonneg := square_nonneg L
  have bound (n) (hn : n∈xs) : logs (mangoldtBase N n)*logs (mangoldtBase N (N-n))≤L^2 := by
    have mem := List.mem_filter.mp hn
    have nr := List.mem_range.mp mem.1
    obtain ⟨a,b⟩ := (show 0<mangoldtBase N n ∧ 0<mangoldtBase N (N-n) from of_decide_eq_true mem.2)
    obtain ⟨ap,al⟩ := log_cost (by omega) a logs range
    obtain ⟨bp,bl⟩ := log_cost (Nat.sub_le N n) b logs range
    have := Rat.mul_le_mul_of_nonneg_right al bp
    have := Rat.mul_le_mul_of_nonneg_left bl (Rat.le_trans ap al)
    grind
  have byMass := sum_le xs bound
  have scalar (l : List Nat) : totalOn l (fun _ => L^2)=(l.length:Rat)*L^2 := by
    induction l with
    | nil => simp [totalOn]
    | cons a l ih =>
      change L^2+totalOn l _=_
      simp [ih,Lean.Grind.Semiring.natCast_succ]; grind
  rw [scalar] at byMass
  have card : (xs.length:Rat) ≤ (siftCount N N (primeSites N D even):Rat)+2*(D:Rat)*N.log2 := by
    have hd := pair_count N D even
    exact_mod_cast (show xs.length≤siftCount N N (primeSites N D even)+2*D*N.log2 by simpa [Nat.mul_assoc] using hd)
  have sieve := goldbach_harmonic_sieve N N D R even hr rd
  dsimp only at sieve
  have comb : (xs.length:Rat)≤(N:Rat)*correction N (primeSites N D even)/(harmonic R)^2+
      (D:Rat)^4+2*(D:Rat)*N.log2 := by grind only
  have hi := Rat.mul_le_mul_of_nonneg_left comb nonneg
  change totalOn xs _≤_
  grind only

end Window.Sieve
