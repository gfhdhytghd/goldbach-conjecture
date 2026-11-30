import Sub7120ShortGoldbach1Plus1.Wheel.Periods

namespace Sub7120ShortGoldbach1Plus1.Wheel
open Std Lean.Grind
attribute [local instance] Semiring.natCast

theorem divides_product (qs : List Nat) (q : Nat) (hq : q ∈ qs) : q ∣ qs.prod := by
  induction qs with
  | nil => simp at hq
  | cons v vs ih =>
    simp only [List.prod_cons]
    rcases List.mem_cons.mp hq with rfl | h
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih h) (Nat.dvd_mul_left _ _)

def phi (ps : List Nat) := (ps.map (fun p => p-1)).prod

/-- Finite squarefree divisors represented by their prime lists. -/
def divisors : List Nat → List (List Nat)
  | [] => [[]]
  | p::ps => divisors ps ++ (divisors ps).map (p::·)

def unitAt (ps : List Nat) (u : Nat) := ps.all fun p => u%p != 0
def survives (ps : List Nat) (n u : Nat) := ps.all fun p => n%p != u%p
def good (ps : List Nat) (t : Nat) :=
  (List.range ps.prod).filter fun r => unitAt ps r && survives ps t r

variable {K : Type} [Field K]

def normalizer (ps : List Nat) : K := (ps.map fun (p : Nat) => (1:K)+((p:K)-1)⁻¹).prod

theorem divisor_identity (ps : List Nat) (n u : Nat) :
    sumOn (divisors ps) (fun ds => ker (K:=K) ds n u) =
      if survives ps n u then normalizer ps else 0 := by
  induction ps with
  | nil => simp [divisors,survives,normalizer,Semiring.add_zero]
  | cons p ps ih =>
    simp only [divisors,sappend,smap,ker_cons,smul,ih]
    by_cases h : n%p=u%p <;> cases e : survives ps n u <;>
      simp [kp,h,survives,normalizer] at * <;> grind

/-- The small-prime class filter is constant on each residue modulo W. -/
theorem class_filter (ps : List Nat) {n t u : Nat} (nt : n%ps.prod=t%ps.prod)
    (pos : 0<ps.prod) (hu : unitAt ps u = true) : u%ps.prod ∈ good ps t ↔ survives ps n u = true := by
  have modW (p : Nat) (hp : p∈ps) (j : Nat) :
      (j%ps.prod)%p=j%p := Nat.mod_mod_of_dvd _ (divides_product ps p hp)
  have eq (p : Nat) (hp : p∈ps) : t%p=n%p := by rw [← modW p hp t,← nt,modW p hp n]
  simp only [good,List.mem_filter,List.mem_range,Bool.and_eq_true]
  rw [show unitAt ps (u%ps.prod)=true by
        apply List.all_eq_true.mpr; intro p hp; rw [modW p hp]; exact List.all_eq_true.mp hu p hp]
  simp only [Nat.mod_lt u pos,true_and]
  unfold survives
  simp only [List.all_eq_true]
  exact ⟨fun h p hp => by simpa only [modW p hp, eq p hp] using h p hp,
    fun h p hp => by simpa only [modW p hp, eq p hp] using h p hp⟩

def bucket (xs : List Nat) (mass : Nat → K) (W s r u : Nat) :=
  sumOn xs (fun i => if i%W=r ∧ i%s=u then mass i else 0)

def coefficient (ps : List Nat) (t : Nat) (norm : K) (xs : List Nat) (mass : Nat → K)
    (qs : List Nat) (u : Nat) := norm * sumOn (good ps t) (fun r => bucket xs mass ps.prod qs.prod r u)

def conditioned (ps : List Nat) (t : Nat) (norm : K) (xs : List Nat) (mass : Nat → K)
    (qs : List Nat) (n : Nat) :=
  row id (fun rs => List.range rs.prod) (coefficient ps t norm xs mass) qs n

def starRow (ps qs : List Nat) (xs : List Nat) (mass : Nat → K) (n : Nat) :=
  sumOn xs fun i => mass i * sumOn (divisors ps) (fun ds => ker ds n i) * ker qs n i

theorem condition_identity (ps qs : List Nat) (xs : List Nat) (mass : Nat → K)
    (t n : Nat) (norm D : K) (sc : D*norm=normalizer ps)
    (wp : 0<ps.prod) (sp : 0<qs.prod) (nt : n%ps.prod=t%ps.prod)
    (unit : ∀ i ∈ xs, unitAt ps i=true) :
    starRow ps qs xs mass n = D*conditioned ps t norm xs mass qs n := by
  let G := good ps t
  let us := List.range qs.prod
  have gd : G.Nodup := List.Pairwise.filter _ List.nodup_range
  let F := fun i r u => if i%ps.prod=r ∧ i%qs.prod=u then mass i*ker qs n u else (0:K)
  have rebin (i : Nat) : sumOn us (fun u => sumOn G (fun r => F i r u)) =
      if i%ps.prod ∈ G then mass i*ker qs n i else 0 := by
    rw [sswap]
    have reduce (r : Nat) : sumOn us (fun u => F i r u) =
        if i%ps.prod=r then mass i*ker qs n i else 0 := by
      by_cases h : i%ps.prod=r
      · have eq := spoint us List.nodup_range (i%qs.prod) (fun u => mass i*ker qs n u)
        have same : ker (K:=K) qs n (i%qs.prod) = ker qs n i := by
          unfold ker; apply congrArg List.prod; apply List.map_congr_left
          intro q hq; simp [kp,Nat.mod_mod_of_dvd _ (divides_product qs q hq)]
        simpa [us,F,h,Nat.mod_lt i sp,same] using eq
      · simp [F,h]
    simp only [reduce]
    exact spoint G gd _ (fun _ => mass i*ker qs n i)
  have cells (u r : Nat) : bucket xs mass ps.prod qs.prod r u * ker qs n u =
      sumOn xs (fun i => F i r u) := by
    unfold bucket; rw [CommSemiring.mul_comm,← smul]; apply scongr; intro i _
    unfold F; split <;> grind
  have factor : D*conditioned ps t norm xs mass qs n =
      normalizer ps * sumOn us (fun u => sumOn G (fun r => sumOn xs (fun i => F i r u))) := by
    unfold conditioned row coefficient
    change D * sumOn us _ = _
    rw [← sc, Semiring.mul_assoc]
    congr 1
    rw [← smul]
    apply scongr; intro u _
    change (norm*sumOn G _)*ker qs n u = _
    rw [Semiring.mul_assoc]; congr 1
    rw [CommSemiring.mul_comm, ← smul]
    apply scongr; intro r _
    rw [CommSemiring.mul_comm, cells]
  rw [factor]
  unfold starRow
  have swap (u : Nat) : sumOn G (fun r => sumOn xs (fun i => F i r u)) =
      sumOn xs (fun i => sumOn G (fun r => F i r u)) := sswap _ _ _
  simp only [swap]; rw [sswap, ← smul]
  apply scongr; intro i hi
  rw [divisor_identity, rebin]
  have iff := class_filter ps nt wp (unit i hi)
  change (i%ps.prod ∈ G ↔ _) at iff
  by_cases e : survives ps n i=true <;> simp [e,iff] <;> grind


end Sub7120ShortGoldbach1Plus1.Wheel
