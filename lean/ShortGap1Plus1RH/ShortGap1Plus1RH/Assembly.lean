import ShortGap1Plus1RH.Moments
import ShortGap1Plus1RH.Spectral

namespace ShortGap1Plus1RH

abbrev SignedSite := Site × Bool

def reflectedSites (r : Nat) : List SignedSite :=
  (sites r).flatMap fun j => [(j,false),(j,true)]

def reflectedWeight (r : Nat) (s : SignedSite) := siteWeight r s.1

def gridScore (n r m : Nat) (s : SignedSite) :=
  let y := position n r s.1
  score n m (if s.2 then (n : Rat)-y else y)

theorem unfold_pair (r : Nat) (f : SignedSite → Rat) :
    weighted (reflectedSites r) (reflectedWeight r) f =
      weighted (sites r) (siteWeight r) (fun j => f (j,false)+f (j,true)) := by
  unfold weighted reflectedSites
  rw [sumQ_flatMap]
  apply sumQ_congr
  intro i _
  simp only [sumQ, reflectedWeight]; grind

def layerJump (i : Nat) : Nat :=
  if i = 8 then cellUnits 4 i else cellUnits 4 i - cellUnits 4 (i-1)

def level (i : Nat) : Rat := (layerJump i : Rat)/10000

def layerBase (r i : Nat) (s : SignedSite) : Rat :=
  if i ≤ s.1.1 then (1/128 : Rat)/((r+1 : Nat) : Rat) else 0

theorem layer_checks :
    (cells.all fun j => decide (((cells.filter (· ≤ j)).map layerJump).sum = cellUnits 4 j))
    ∧ sumQ cells level = (9306/10000 : Rat) := by decide +kernel

private theorem site_cell {r : Nat} {s : SignedSite} (hs : s ∈ reflectedSites r) :
    s.1.1 ∈ cells := by
  obtain ⟨j, hj, hjs⟩ := List.mem_flatMap.mp hs
  obtain ⟨i, hi, hji⟩ := List.mem_flatMap.mp hj
  obtain ⟨k, _, hki⟩ := List.mem_map.mp hji
  subst j
  simp at hjs
  rcases hjs with rfl | rfl <;> exact hi

private theorem layer_sum_at {j : Nat} (hj : j ∈ cells) :
    sumQ cells (fun i => if i ≤ j then level i else 0) = (cellUnits 4 j : Rat)/10000 := by
  have cert : cells.all (fun j => decide (
    sumQ cells (fun i => if i ≤ j then level i else 0) = (cellUnits 4 j : Rat)/10000)) :=
    by decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp cert) j hj)

private theorem layer_weight {r : Nat} {s : SignedSite} (hs : s ∈ reflectedSites r) :
    reflectedWeight r s = sumQ cells (fun i => level i*layerBase r i s) := by
  have h := layer_sum_at (site_cell hs)
  let v : Rat := (1/128 : Rat) / ((r+1 : Nat) : Rat)
  have rearrange (i) : level i * layerBase r i s = v*(if i ≤ s.1.1 then level i else 0) := by
    dsimp only [v, layerBase]; split <;> grind
  rw [sumQ_congr (fun i _ => rearrange i), sumQ_scale, h]
  dsimp [reflectedWeight, siteWeight, v]
  simp only [Rat.div_def]; grind

theorem layer_cake (r : Nat) (f : SignedSite → Rat) :
    weighted (reflectedSites r) (reflectedWeight r) f =
      sumQ cells (fun i => level i * weighted (reflectedSites r) (layerBase r i) f) := by
  unfold weighted
  calc
    _ = sumQ (reflectedSites r) (fun s => sumQ cells (fun i => level i*(layerBase r i s*f s))) := by
      apply sumQ_congr
      intro s hs
      rw [layer_weight hs]
      calc
        _ = f s*sumQ cells (fun i => level i*layerBase r i s) := Rat.mul_comm _ _
        _ = _ := by rw [← sumQ_scale]; apply sumQ_congr; intros; grind
    _ = _ := by rw [sumQ_swap]; simp only [sumQ_scale]

private theorem reflected_mass (r : Nat) :
    weighted (reflectedSites r) (reflectedWeight r) (fun _ => 1) = (211017/640000 : Rat) := by
  rw [unfold_pair]
  have h := weighted_scale (sites r) (siteWeight r) 2 (fun _ => 1)
  rw [exact_half_mass] at h
  have hh : (1 : Rat)+1 = 2*1 := by decide +kernel
  simp only [hh]; grind

/-- Normalized form of the one-level first moment deduction. D is the
    interior prime mass, and F is the mass of one complete detector window. -/
theorem one_level_first_moment {F D observed length left δ E : Rat}
    (δpos : 0 ≤ δ) (Ferr : 1-δ ≤ F) (Fcap : F ≤ 1) (Fpos : 0 ≤ F)
    (hlen : 0 ≤ length) (hleft : 0 ≤ left) (herr : 0 ≤ E) (sumCap : left+length ≤ 1)
    (thetaBound : length-δ*left-E ≤ D) (interior : F*D ≤ observed) :
    length-δ-E ≤ observed := by
  have h₁ := Rat.mul_le_mul_of_nonneg_left thetaBound Fpos
  have h₂ := Rat.mul_le_mul_of_nonneg_right Ferr hlen
  have h₃ := Rat.mul_le_mul_of_nonneg_right Fcap (Rat.mul_nonneg δpos hleft)
  have h₄ := Rat.mul_le_mul_of_nonneg_right Fcap herr
  have h₅ := Rat.mul_le_mul_of_nonneg_left sumCap δpos
  grind

/-- A level first-moment bound suffices on each of the 56 symmetric intervals.
    The exact sampled level mass is used even on a nontrivial refinement. -/
theorem first_from_levels (r : Nat) (f : SignedSite → Rat)
    (hlevels : ∀ i ∈ cells,
      weighted (reflectedSites r) (layerBase r i) (fun _ => 1) - 1/100000 ≤
      weighted (reflectedSites r) (layerBase r i) f) :
    211017/640000 - 1/100000 ≤ weighted (reflectedSites r) (reflectedWeight r) f := by
  let A i := weighted (reflectedSites r) (layerBase r i) (fun _ => 1)
  let B i := weighted (reflectedSites r) (layerBase r i) f
  have nonneg (i) : 0 ≤ level i := by
    unfold level; rw [Rat.div_def]
    exact Rat.mul_nonneg Rat.natCast_nonneg (by decide +kernel)
  have pt (i) (hi : i ∈ cells) :
      level i*A i + (-1/100000)*level i ≤ level i*B i := by
    have bound : A i - 1/100000 ≤ B i := hlevels i hi
    have := Rat.mul_le_mul_of_nonneg_left bound (nonneg i)
    grind
  have sum := sumQ_mono pt
  rw [sumQ_add, sumQ_scale, layer_checks.2] at sum
  have m := layer_cake r (fun _ => 1)
  rw [reflected_mass] at m
  rw [layer_cake]
  change _ ≤ sumQ cells (fun i => level i*B i)
  change _ = sumQ cells (fun i => level i*A i) at m
  grind

/-- All data are on the actual prime grid. B is signed, P is the nonnegative
    higher-power field. The energy caps have spare room for rational approximation. -/
theorem finite_moments_from_components (n r m : Nat) (A B P : SignedSite → Rat)
    (box : SignedSite → Rat) (cap mass factor : Rat)
    (hlevels : ∀ i ∈ cells,
      weighted (reflectedSites r) (layerBase r i) (fun _ => 1) - 1/100000 ≤
      weighted (reflectedSites r) (layerBase r i) (gridScore n r m))
    (split : ∀ s ∈ reflectedSites r, gridScore n r m s-1 = A s+B s-P s)
    (hA : weighted (reflectedSites r) (reflectedWeight r) (fun s => A s^2) ≤ (571/1000)^2)
    (hB : weighted (reflectedSites r) (reflectedWeight r) (fun s => B s^2) ≤ (1/1000000)^2)
    (hbox : ∀ s ∈ reflectedSites r, 0 ≤ box s ∧ box s ≤ cap)
    (hc : 0 ≤ cap) (hf : 0 ≤ factor)
    (hscale : ∀ s ∈ reflectedSites r, reflectedWeight r s*(P s)^2 ≤ factor*(box s)^2)
    (hPmass : weighted (reflectedSites r) (fun _ => 1) box ≤ mass)
    (hPprod : factor*(cap*mass) ≤ (15/10000)^2) : FinitePrimeMoments n := by
  have hw (s) (_ : s ∈ reflectedSites r) : 0 ≤ reflectedWeight r s := siteWeight_nonneg r s.1
  have μ := first_from_levels r (gridScore n r m) hlevels
  have u := prime_power_second_moment (xs := reflectedSites r) (w := fun _ => 1)
    (fun _ _ => by decide +kernel) hbox hc hPmass
  simp only [weighted, Rat.one_mul] at u
  have hbound := sumQ_mono (xs := reflectedSites r) hscale
  rw [sumQ_scale] at hbound
  have power := Rat.le_trans hbound
    (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left u hf) hPprod)
  have mPower : weighted (reflectedSites r) (reflectedWeight r) (fun s => (-P s)^2) ≤ (15/10000)^2 := by
    have eqn (s) : (-P s)^2 = P s^2 := by grind
    simpa only [weighted, eqn] using power
  have ab := combine_norms hw (by decide +kernel : (0 : Rat) < 571/1000)
    (by decide +kernel : (0 : Rat) < 1/1000000) hA hB
  have abp := combine_norms hw (by decide +kernel : (0 : Rat) < 571/1000+1/1000000)
    (by decide +kernel : (0 : Rat) < 15/10000) ab mPower
  have v : weighted (reflectedSites r) (reflectedWeight r) (fun s => (gridScore n r m s-1)^2) ≤
      329/1000 := by
    calc
      _ = weighted (reflectedSites r) (reflectedWeight r) (fun s => ((A s+B s)+(-P s))^2) := by
        apply sumQ_congr
        intro s hs; simp only [split s hs]; grind
      _ ≤ _ := Rat.le_trans abp (by decide +kernel)
  rw [unfold_pair] at μ v
  exact ⟨r, m, μ, v⟩

end ShortGap1Plus1RH
