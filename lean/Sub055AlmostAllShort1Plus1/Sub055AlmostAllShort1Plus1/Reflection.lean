import Sub055AlmostAllShort1Plus1.Multiplicity

namespace Sub055AlmostAllShort1Plus1

theorem mem_evenTargets {U H n : Nat} :
    n ∈ evenTargets U H ↔ U < n ∧ n ≤ U+H ∧ n%2=0 := by
  simp only [evenTargets,List.mem_filter,List.mem_range',Nat.one_mul,beq_iff_eq]
  constructor
  · rintro ⟨⟨i,hi,hn⟩,he⟩
    exact ⟨by omega,by omega,he⟩
  · rintro ⟨h1,h2,he⟩
    exact ⟨⟨n-(U+1),by omega,by omega⟩,he⟩

theorem half_window (U H : Nat) : H/2 ≤ (evenTargets U H).length := by
  let start := U+2-U%2
  let xs := (List.range (H/2)).map (fun i => start+2*i)
  have nd : xs.Nodup := List.pairwise_map.mpr <|
    (List.nodup_range (n:=H/2)).imp fun {a b} h e => h (by omega)
  have sub : xs ⊆ evenTargets U H := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hn
    have := List.mem_range.mp hi
    apply mem_evenTargets.mpr
    dsimp [start]
    omega
  simpa [xs] using nd.length_le_of_subset sub

private theorem moment_add (xs : List Nat) (f g : Nat → Nat) :
    moment xs (fun n => f n + g n) = moment xs f + moment xs g := by
  induction xs with
  | nil => simp [moment]
  | cons x xs ih => simp [moment] at *; omega

private theorem moment_le {xs : List Nat} {f g : Nat → Nat} (h : ∀ x ∈ xs, f x ≤ g x) :
    moment xs f ≤ moment xs g := by
  induction xs with
  | nil => simp [moment]
  | cons x xs ih =>
    have := ih (fun n hn => h n (by simp [hn]))
    have hx := h x (by simp)
    simp [moment] at *; omega

private theorem moment_const (xs : List Nat) (k : Nat) :
    moment xs (fun _ => k) = xs.length*k := by
  induction xs with
  | nil => simp [moment]
  | cons x xs ih => simp [moment,Nat.add_mul] at *; omega

private theorem transpose (xs ys : List Nat) (f : Nat → Nat → Nat) :
    moment xs (fun x => moment ys (f x)) = moment ys (fun y => moment xs (fun x => f x y)) := by
  induction xs with
  | nil => change 0 = moment ys (fun _ => 0); simp [moment_const]
  | cons x xs ih =>
    change moment ys (f x) + moment xs (fun i => moment ys (f i)) =
      moment ys (fun y => f x y + moment xs (fun i => f i y))
    rw [moment_add,ih]

private theorem indicators (xs : List Nat) (b : Nat → Bool) :
    moment xs (fun n => if b n then 1 else 0) = (xs.filter b).length := by
  induction xs with
  | nil => simp [moment]
  | cons n xs ih => cases e : b n <;> simp [moment,e] at * <;> omega

def hit (Y n q : Nat) : Bool := decide (q ≤ n ∧ n-q ∈ primeSummands Y n)

private theorem row_cap {qs : List Nat} (nd : qs.Nodup) (Y n : Nat) :
    (qs.filter (hit Y n)).length ≤ (primeSummands Y n).length := by
  let vs := qs.filter (hit Y n)
  have mem {q} (h : q ∈ vs) : q ≤ n ∧ n-q ∈ primeSummands Y n :=
    of_decide_eq_true (List.mem_filter.mp h).2
  have uniq : vs.Nodup := nd.filter _
  have img : (vs.map (fun q => n-q)).Nodup := List.pairwise_map.mpr <|
    uniq.imp_of_mem fun ha hb ne eq => ne (by have := (mem ha).1; have := (mem hb).1; omega)
  have sub : vs.map (fun q => n-q) ⊆ primeSummands Y n := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact (mem hq).2
  simpa [vs] using img.length_le_of_subset sub

theorem odd_of_prime {p : Nat} (hp : p.Prime) (big : 2 < p) : p%2=1 := by
  by_cases h : p%2=0
  · have hd := (Nat.prime_iff_divisors.mp hp).2 2 (Nat.dvd_of_mod_eq_zero h)
    omega
  · omega

/-- Double counts actual reflected prime incidences. near q can be the
backward interval of the scalar analytic input, with bad endpoints deleted. -/
theorem reflected_first_moment {U H Y k : Nat} (qs : List Nat) (near : Nat → List Nat)
    (nd : qs.Nodup) (largePrime : ∀ q ∈ qs, q.Prime ∧ 2 < q)
    (unique : ∀ q ∈ qs, (near q).Nodup) (supply : ∀ q ∈ qs, k ≤ (near q).length)
    (eligible : ∀ q ∈ qs, ∀ p ∈ near q,
      p.Prime ∧ 2 < p ∧ Y < p ∧ p ≤ 2*Y ∧ U < q+p ∧ q+p ≤ U+H) :
    qs.length*k ≤ moment (evenTargets U H) (fun n => (primeSummands Y n).length) := by
  let ns := evenTargets U H
  let f := fun q n => if hit Y n q then 1 else 0
  have col (q : Nat) (member : q ∈ qs) : k ≤ moment ns (f q) := by
    have qspec := largePrime q member
    have un : ((near q).map (fun p => q+p)).Nodup := List.pairwise_map.mpr <|
      (unique q member).imp fun {a b} h e => h (by omega)
    have sub : (near q).map (fun p => q+p) ⊆ ns.filter (fun n => hit Y n q) := by
      intro n hn
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hn
      obtain ⟨pp,pbig,lo,hi,left,right⟩ := eligible q member p hp
      have po := odd_of_prime pp pbig
      have qo := odd_of_prime qspec.1 qspec.2
      have witness : p ∈ primeSummands Y (q+p) :=
        mem_primeSummands.mpr ⟨lo,hi,q,pp,qspec.1,by omega⟩
      apply List.mem_filter.mpr
      refine ⟨mem_evenTargets.mpr ⟨left,right,by omega⟩,?_⟩
      simp [hit,witness]
    have : (near q).length ≤ (ns.filter (fun n => hit Y n q)).length := by
      simpa using un.length_le_of_subset sub
    exact Nat.le_trans (supply q member) (by simpa [f,indicators] using this)
  have lower := moment_le (xs:=qs) (f:=fun _ => k) col
  have upper := moment_le (xs:=ns) (g:=fun n => (primeSummands Y n).length)
    (f:=fun n => moment qs (fun q => f q n)) fun n _ => by
      simpa [f,indicators] using row_cap nd Y n
  rw [transpose qs ns f] at lower
  exact Nat.le_trans (by simpa [moment_const] using lower) upper

def logScale (U H C : Nat) := (C+1)*((2*(U+H)+1).log2+1)^2
def countLevel (U H Y C : Nat) := Y/logScale U H C + 1

theorem countLevel_spec (U H Y C : Nat) : Y ≤ logScale U H C * countLevel U H Y C := by
  have pos : 0 < logScale U H C := Nat.mul_pos (by omega : 0<C+1)
    (Nat.pow_pos (by omega : 0<(2*(U+H)+1).log2+1))
  have := Nat.mod_add_div Y (logScale U H C)
  have := Nat.mod_lt Y pos
  unfold countLevel
  rw [Nat.mul_add,Nat.mul_one]
  omega

/-- The inputs count individual primes and give a second moment. The output
lists distinct even targets and distinct small primes with their prime partners. -/
theorem rich_block {U H Y B C k : Nat} (qs : List Nat) (near : Nat → List Nat)
    (nd : qs.Nodup) (largePrime : ∀ q ∈ qs, q.Prime ∧ 2 < q)
    (unique : ∀ q ∈ qs, (near q).Nodup) (supply : ∀ q ∈ qs, k ≤ (near q).length)
    (eligible : ∀ q ∈ qs, ∀ p ∈ near q,
      p.Prime ∧ 2 < p ∧ Y < p ∧ p ≤ 2*Y ∧ U < q+p ∧ q+p ≤ U+H)
    (hb : 0 < B) (mass : 2*countLevel U H Y C*(evenTargets U H).length ≤ qs.length*k)
    (second : moment (evenTargets U H) (fun n => (primeSummands Y n).length^2) ≤
      B*(evenTargets U H).length*(countLevel U H Y C)^2) :
    ∃ ns : List Nat, ns.Nodup ∧ H/2 ≤ B*ns.length ∧
      ∀ n ∈ ns, U < n ∧ n ≤ U+H ∧ n%2=0 ∧
        ∃ ps : List Nat, ps.Nodup ∧ Y ≤ logScale U H C * ps.length ∧
          ∀ p ∈ ps, Y < p ∧ p ≤ 2*Y ∧ ∃ q, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n := by
  let t := countLevel U H Y C
  let ns := evenTargets U H
  let good := ns.filter (fun n => decide (t ≤ (primeSummands Y n).length))
  have first := Nat.le_trans mass (reflected_first_moment qs near nd largePrime unique supply eligible)
  have count := binary_prime_multiplicity hb (show 0<t by simp [t,countLevel]) first
    (by simpa [Nat.pow_succ] using second)
  have ndt : ns.Nodup := (List.nodup_range' _).filter _
  refine ⟨good,ndt.filter _,Nat.le_trans (half_window U H) count,?_⟩
  intro n hn
  have hm := List.mem_filter.mp hn
  obtain ⟨wl,wr,ev⟩ := mem_evenTargets.mp hm.1
  have ht : t ≤ (primeSummands Y n).length := of_decide_eq_true hm.2
  exact ⟨wl,wr,ev,primeSummands Y n,primeSummands_nodup _ _,
    Nat.le_trans (countLevel_spec U H Y C) (Nat.mul_le_mul_left _ ht),
    fun _ hp => mem_primeSummands.mp hp⟩

end Sub055AlmostAllShort1Plus1
