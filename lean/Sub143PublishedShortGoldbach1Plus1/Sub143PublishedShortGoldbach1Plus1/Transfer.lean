import Sub143PublishedShortGoldbach1Plus1.Shifts
import Sub143PublishedShortGoldbach1Plus1.AnalyticBridge

namespace Sub143PublishedShortGoldbach1Plus1

private theorem odd_of_prime {p : Nat} (h : p.Prime) (h2 : 2<p) : p%2=1 := by
  apply Classical.byContradiction
  intro he
  have hd : 2∣p := Nat.dvd_of_mod_eq_zero (by omega)
  have := ((prime_iff p).mp h).2 2 hd
  omega

/-- Published long counts and the almost-all short counts supply these
integer rows after reflection. A bad start is charged at most once. -/
structure Tile (Y : Nat) where
  U : Nat
  width : Nat
  primes : List Nat
  badStarts : List Nat
  rowLength : Nat → Nat
  goodCount : Nat
  primeCount : Nat
  distinct : primes.Nodup
  many : goodCount+badStarts.length ≤ primes.length
  longPrime : ∀ q ∈ primes, q.Prime ∧ 2<q ∧ q≤U
  insideBand : ∀ q ∈ primes, Y≤U-q ∧ 2≤Y ∧
    U-q+rowLength (U-q)≤2*Y ∧ rowLength (U-q)≤width
  compared : ∀ q ∈ primes, U-q ∉ badStarts → ∃ R : AnalyticRow (U-q) (rowLength (U-q)),
    (primeCount : Rat) ≤ R.norm/100

theorem tile_mass {Y : Nat} (t : Tile Y) :
    t.primeCount*t.goodCount ≤ mass (reps Y) (window t.U t.width) := by
  let good := t.primes.filter fun q => !(t.badStarts.contains (t.U-q))
  let bad := t.primes.filter fun q => t.badStarts.contains (t.U-q)
  have nd : (bad.map (fun q => t.U-q)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem (R := fun a b => a ≠ b) _ (List.Pairwise.filter _ t.distinct)
    intro a b ha hb hab
    have := (t.longPrime a (List.mem_filter.mp ha).1).2.2
    have := (t.longPrime b (List.mem_filter.mp hb).1).2.2
    omega
  have sub : bad.map (fun q => t.U-q) ⊆ t.badStarts := by
    intro u hu
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hu
    simpa using (List.mem_filter.mp hq).2
  have hb : bad.length≤t.badStarts.length := by simpa using nd.length_le_of_subset sub
  have split (f : Nat → Bool) (qs : List Nat) : (qs.filter (fun q => !f q)).length +
      (qs.filter f).length = qs.length := by
    induction qs with
    | nil => rfl
    | cons q qs ih => cases he : f q <;> simp [he] <;> omega
  have hm := t.many
  have hs : good.length+bad.length=t.primes.length := split _ _
  apply Nat.le_trans (Nat.mul_le_mul_left _ (show t.goodCount ≤ good.length by omega))
  apply first_moment_of_shifts _ good _ _ (List.Pairwise.filter _ t.distinct)
  intro q hq
  obtain ⟨hq,hgood⟩ := List.mem_filter.mp hq
  have hb' : t.U-q ∉ t.badStarts := by simpa using hgood
  have hprime := t.longPrime q hq
  obtain ⟨hy,h2,hscale,hwidth⟩ := t.insideBand q hq
  let small := primeList (t.U-q) (t.rowLength (t.U-q))
  have hpnd : small.Nodup := List.Pairwise.filter _ (List.nodup_range' (step := 1) (by decide))
  have hsum : (small.map (fun p => p+q)).Nodup := by
    apply List.pairwise_map.mpr
    exact hpnd.imp (by intro a b h; omega)
  have sub' : small.map (fun p => p+q) ⊆ (window t.U t.width).filter (fun n => hit Y n q) := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hn
    obtain ⟨hw,hp'⟩ := List.mem_filter.mp hp
    have hwin := window_spec.mp hw
    have prime : p.Prime := of_decide_eq_true hp'
    have po := odd_of_prime prime (by omega)
    have qo := odd_of_prime hprime.1 hprime.2.1
    apply List.mem_filter.mpr
    refine ⟨window_spec.mpr ⟨by omega, by omega⟩, ?_⟩
    apply decide_eq_true
    refine ⟨by omega, by omega, mem_summands.mpr ?_⟩
    simpa using (show Y<p ∧ p≤2*Y ∧ p≤p+q ∧ p.Prime ∧ ((p+q)-p).Prime from
      ⟨by omega, by omega, by omega, prime, by simpa using hprime.1⟩)
  have cnt := hsum.length_le_of_subset sub'
  obtain ⟨row, floorBound⟩ := t.compared q hq hb'
  have low := Rat.natCast_le_natCast.mp (Rat.le_trans floorBound (prime_count_from_branches row))
  rw [List.countP_eq_length_filter]
  simpa [small] using Nat.le_trans low (by simpa [small] using cnt)

def tileTargets {Y : Nat} (ts : List (Tile Y)) := ts.flatMap fun t => window t.U t.width

theorem tiles_mass {Y : Nat} (ts : List (Tile Y)) :
    (ts.map (fun t => t.primeCount*t.goodCount)).sum ≤ mass (reps Y) (tileTargets ts) := by
  induction ts with
  | nil => simp [tileTargets, mass]
  | cons t ts ih =>
    have h := Nat.add_le_add (tile_mass t) ih
    simpa [tileTargets, mass] using h

/-- For C>0 this integer threshold has order Y/log² X on the indicated scales. -/
def level (C Y X : Nat) := Y/(C*(1+X.log2)^2)+1

/-- h is the floor of X^(a/b), expressed without a real-power library. -/
def FloorPower (X h a b : Nat) : Prop := h^b≤X^a ∧ X^a<(h+1)^b

structure ScaleInputs (start B C : Nat) (width scale : Nat → Nat) (a b d e : Nat) : Prop where
  consts : 0<B ∧ 0<C
  widthSpec : ∀ X, start≤X → FloorPower X (width X) a b ∧ 0<width X
  scaleSpec : ∀ X, start≤X → FloorPower X (scale X) d e
  tiles : ∀ X, start≤X → ∃ (ts : List (Tile (scale X))) (tail : List Nat),
    tileTargets ts ++ tail = window X (width X) ∧
    2*level C (scale X) X*width X≤(ts.map (fun t => t.primeCount*t.goodCount)).sum
  squares : ∀ X, start≤X → energy (reps (scale X)) (window X (width X)) ≤
    B*level C (scale X) X*level C (scale X) X*width X

abbrev PrimeInputs (start B C : Nat) (w y : Nat → Nat) := ScaleInputs start B C w y 229 10000 263 500

private theorem capacity_sum {Y d : Nat} (ts : List (Tile Y))
    (h : ∀ t ∈ ts, 4*d*t.width ≤ t.primeCount*t.goodCount) :
    4*d*(ts.map (·.width)).sum ≤ (ts.map (fun t => t.primeCount*t.goodCount)).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have he := h t (by simp)
    have hr := ih (fun q hq => h q (by simp [hq]))
    simpa only [List.map_cons, List.sum_cons, Nat.mul_add] using Nat.add_le_add he hr

private theorem energy_majorant (r major : Nat → Nat) (d : Nat) (xs : List Nat)
    (h : ∀ n ∈ xs, r n≤d*major n) : energy r xs≤d*d*energy major xs := by
  induction xs with
  | nil => simp [energy]
  | cons n ns ih =>
    have hn := h n (by simp)
    have hs := Nat.mul_le_mul hn hn
    have hr := ih (fun m hm => h m (by simp [hm]))
    simp only [energy, List.map_cons, List.sum_cons] at *
    grind

/-- The two moment hypotheses follow from local tile capacities and the
pointwise upper sieve, with a bounded mean square for its singular factor. -/
theorem ScaleInputs.of_sieve {start B C a b d e : Nat} {w y : Nat → Nat}
    (positive : 0<B ∧ 0<C)
    (width : ∀ X, start≤X → FloorPower X (w X) a b ∧ 0<w X)
    (scale : ∀ X, start≤X → FloorPower X (y X) d e)
    (blocks : ∀ X, start≤X → ∃ (ts : List (Tile (y X))) (tail : List Nat),
      tileTargets ts ++ tail = window X (w X) ∧ w X≤2*(ts.map (·.width)).sum ∧
      ∀ t ∈ ts, 4*level C (y X) X*t.width ≤ t.primeCount*t.goodCount)
    (upper : ∀ X, start≤X → ∃ major : Nat → Nat,
      (∀ n ∈ window X (w X), reps (y X) n ≤ level C (y X) X*major n) ∧
      energy major (window X (w X)) ≤ B*w X) : ScaleInputs start B C w y a b d e where
  consts := positive
  widthSpec := width
  scaleSpec := scale
  tiles := by
    intro X hX
    obtain ⟨ts,tail,cover,half,localBound⟩ := blocks X hX
    refine ⟨ts,tail,cover,?_⟩
    have hh := Nat.mul_le_mul_left (2*level C (y X) X) half
    apply Nat.le_trans ?_ (capacity_sum ts localBound)
    grind
  squares := by
    intro X hX
    obtain ⟨major,pointwise,upperBound⟩ := upper X hX
    have he := energy_majorant (reps (y X)) major (level C (y X) X) _ pointwise
    have hs := Nat.mul_le_mul_left (level C (y X) X*level C (y X) X) upperBound
    exact Nat.le_trans he (by simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hs)

theorem scalar_moments {start B C a b d e : Nat} {w y : Nat → Nat}
    (I : ScaleInputs start B C w y a b d e) :
    WindowMoments start B w y (fun X => level C (y X) X) := by
  refine ⟨I.consts.1, fun X h => (I.widthSpec X h).2, fun X _ => by simp [level], ?_, I.squares⟩
  intro X hX
  obtain ⟨ts,tail,he,hs⟩ := I.tiles X hX
  rw [← he]
  have hm := Nat.le_trans hs (tiles_mass ts)
  simp only [mass, List.map_append, List.sum_append] at *
  omega

theorem rational_prime_pairs_and_gaps {start B C a b d e : Nat} {w y : Nat → Nat}
    (I : ScaleInputs start B C w y a b d e) {X : Nat} (hX : start≤X) :
    FloorPower X (w X) a b ∧ FloorPower X (y X) d e ∧
    (∃ ns : List Nat, ns.Nodup ∧ w X≤B*ns.length ∧ ∀ n ∈ ns,
      X<n ∧ n≤X+w X ∧ n%2=0 ∧ ∃ ps : List Nat, ps.Nodup ∧ level C (y X) X≤ps.length ∧
        ∀ p ∈ ps, y X<p ∧ p≤2*y X ∧ ∃ q, p.Prime ∧ q.Prime ∧ p+q=n) ∧
    (∀ g', goldbach X ∧ goldbach g' ∧ X<g' →
      (∀ n, X<n → goldbach n → g'≤n) → g'-X≤w X) := by
  have M := scalar_moments I
  refine ⟨(I.widthSpec X hX).1, I.scaleSpec X hX, ?_, fun _ => consecutive_gap M hX⟩
  obtain ⟨nd, count, each⟩ := every_window M hX
  refine ⟨_, nd, count, ?_⟩
  intro n hn
  obtain ⟨hl,hr,hg,hs⟩ := each n hn
  refine ⟨hl,hr,hg.1,summands (y X) n,distinct_summands _ _,hs,?_⟩
  intro p hp
  obtain ⟨h1,h2,h3,hp,hq⟩ := mem_summands.mp hp
  exact ⟨h1,h2,n-p,hp,hq,by omega⟩

theorem prime_pairs_and_gaps {start B C : Nat} {w y : Nat → Nat} (I : PrimeInputs start B C w y)
    {X : Nat} (hX : start≤X) :
    FloorPower X (w X) 229 10000 ∧ FloorPower X (y X) 263 500 ∧
    (∃ ns : List Nat, ns.Nodup ∧ w X≤B*ns.length ∧ ∀ n ∈ ns,
      X<n ∧ n≤X+w X ∧ n%2=0 ∧ ∃ ps : List Nat, ps.Nodup ∧ level C (y X) X≤ps.length ∧
        ∀ p ∈ ps, y X<p ∧ p≤2*y X ∧ ∃ q, p.Prime ∧ q.Prime ∧ p+q=n) ∧
    (∀ g', goldbach X ∧ goldbach g' ∧ X<g' →
      (∀ n, X<n → goldbach n → g'≤n) → g'-X≤w X) :=
  rational_prime_pairs_and_gaps I hX

end Sub143PublishedShortGoldbach1Plus1
