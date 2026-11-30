import ThreeBinSub372RoughChowla1Plus1.Lift

namespace ThreeBinSub372RoughChowla1Plus1

/-- Published ABL with the norm restricted to multiples of the frequency divisor. -/
def Refined (n a b c : Rat) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a ≤ n ∧ 2*n+b+2*c ≤ 1 ∧
    kappa+n+a+5*b+2*c ≤ 2 ∧ 2*n+a+4*b+3*c ≤ 2

theorem raw_abl_ceiling {n a b c : Rat} (h : PublishedSplit n a b c) :
    a+b+c ≤ 167/284 := by
  unfold PublishedSplit kappa at h
  grind

theorem raw_peak {n : Rat} (lo : 1/3 ≤ n) (hi : n ≤ 117/284) :
    PublishedSplit n n (25/142) (117/284-n) := by
  unfold PublishedSplit kappa
  grind

theorem raw_gain_at_three_eighths :
    (167/284:Rat) - ((2+(3+kappa)*(3/8))/(5+3*kappa)) > 21/1000 ∧
    PublishedSplit (3/8) (3749/10000) (1758/10000) (366/10000) := by unfold PublishedSplit kappa; decide +kernel

theorem first_frequency {n a b c : Rat} (h : Refined n a b c) :
    n+a+b+c ≤ 1 ∧ a+b+c < 2/3 ∧ 2*(a+b+c)-a < 2-n ∧
    a+n+2*c+b ≤ 1 := by
  unfold Refined kappa at h
  grind

theorem direct_raw_lengths {n a b c : Rat} (h : PublishedSplit n a b c) :
    n+a+b+c ≤ 1 ∧ a+b+c < 2/3 ∧ 2*(a+b+c)-a < 2-n ∧
    a+n+2*c+b ≤ 1 := by
  have := raw_abl_ceiling h
  unfold PublishedSplit at h
  grind

theorem refined_ceiling {n a b c : Rat} (h : Refined n a b c) : a+b+c ≤ 153/256 := by
  unfold Refined kappa at h
  grind

/-- A first-bin deficit is permitted when that bin freezes at its actual load. -/
theorem common_window {n a b t : Rat} (ha : 0 ≤ a) (hn : a ≤ n) (hb : 0 ≤ b)
    (hc : a+b ≤ t) (ht : t ≤ 3/5) (lo : 2*t-1+2*(n-a) ≤ b)
    (mid : 3*b ≤ 2-kappa-2*t-(n-a)) (off : b ≤ 2-3*t-2*(n-a))
    (floorT : 1/2 ≤ t) :
    Refined n a b (t-a-b) ∧ Disperses n a b (t-a-b) := by
  unfold Refined Disperses kappa at *
  grind

theorem common_peak {n : Rat} (lo : 1/3 ≤ n) (hi : n ≤ 103/256) :
    Refined n n (25/128) (103/256-n) ∧ Disperses n n (25/128) (103/256-n) := by
  unfold Refined Disperses kappa
  grind

theorem two_bins {n t : Rat} (h : n ≤ t) (lo : 1/3 ≤ n)
    (diag : t ≤ 1-n) (spec : 5*t ≤ 2-kappa+3*n) (hi : t ≤ 153/256) :
    Refined n n (t-n) 0 ∧ Disperses n n (t-n) 0 := by
  unfold Refined Disperses kappa at *
  grind

/-- Unconditional positive third modulus slot for a prescribed middle prime. -/
theorem direct_one_pin {n q t : Rat} {xs : List Rat} (hn : 0 ≤ n) (hq : 0 ≤ q)
    (room : q+n ≤ t) (ht : 1/2 ≤ t ∧ t ≤ 3/5) (diag : 2*t-1 ≤ q)
    (spec : 3*q ≤ 2-kappa-2*t) (off : q ≤ 2-3*t) (sq : SquareTail (t-q) xs) :
    Refined n n q (t-n-q) ∧ Disperses n n q (t-n-q) ∧ Packs3 (q::xs) n q (t-n-q) := by
  have h := common_window hn (Rat.le_refl : n ≤ n) hq (by grind) ht.2
    (by grind) (by grind) (by grind) ht.1
  obtain ⟨b,lo,hi,packed⟩ := frozen_prefix (T:=t) (A:=n) (V:=q) (U:=q)
    (xs:=[q]) (ys:=xs) (a:=0) (b:=q) (c:=0)
    (by have hh := Loads.mid (p:=q) Loads.nil; grind) (by grind) hn (by grind) (by grind)
  exact ⟨h.1,h.2,by simpa [show b=q by grind] using packed⟩

/-- The twelve large entries of the explicit ordinary upper support obstruction. -/
theorem raw_bad_capacities {a b c : Rat} (h : PublishedSplit (3/8) a b c)
    (mass : 5864/10000 ≤ a+b+c) :
    a < 9*(45/1000) ∧ b < 4*(45/1000) ∧ c < 45/1000 := by
  unfold PublishedSplit kappa at h
  grind

theorem raw_bad_prefix :
    (List.range 244).all (fun i =>
      let p := if i<12 then 225 else 1
      let spent := 225*min i 12+(i-12)
      decide (spent + (if i%2=0 then 3 else 2)*p ≤ 2935)) = true ∧
    12*225+232 = 2932 := by decide +kernel

theorem raw_bad_pigeonhole {x y z : Nat} (h : x+y+z=12) :
    9 ≤ x ∨ 4 ≤ y ∨ 1 ≤ z := by omega

private theorem rotateTail {xs : List Rat} {a b c : Rat} (h : Packs3 xs a b c) :
    Packs3 xs a c b := by
  induction h with
  | nil a b c => exact .nil a c b
  | first _ ih => exact .first ih
  | middle _ ih => exact .last ih
  | last _ ih => exact .middle ih

private theorem rotateLoad {xs : List Rat} {a b c : Rat} (h : Loads xs a b c) :
    Loads xs a c b := by
  induction h with
  | nil => exact .nil
  | left _ ih => exact .left ih
  | mid _ ih => exact .right ih
  | right _ ih => exact .mid ih

theorem frozen_last {xs ys : List Rat} {a b c n t v u : Rat}
    (load : Loads xs a b c) (left : a ≤ n) (mid : b ≤ t-n-c)
    (hc : v ≤ t-n-c ∧ t-n-c ≤ u) (sq : SquareTail (t-a-b-c) ys) :
    ∃ B, v ≤ B ∧ B ≤ u ∧ Packs3 (xs++ys) n B (t-n-B) := by
  obtain ⟨C,hl,hh,h⟩ := frozen_prefix (ys:=ys) (T:=t) (V:=c) (U:=c) (rotateLoad load)
    (by grind) left (by grind) (by grind)
  exact ⟨t-n-c,hc.1,hc.2,by
    have := rotateTail h
    grind⟩

theorem growing_last {xs ys : List Rat} {a b c n t v u : Rat}
    (load : Loads xs a b c) (left : a ≤ n) (mid : b ≤ u) (last : c ≤ t-n-u)
    (order : v ≤ u) (sq : SquareTail (t-a-b-c) ys) (small : ∀ p ∈ ys, p ≤ u-v) :
    ∃ B, v ≤ B ∧ B ≤ u ∧ Packs3 (xs++ys) n B (t-n-B) := by
  obtain ⟨C,hl,hh,h⟩ := small_prefix (ys:=ys) (T:=t) (V:=t-n-u) (U:=t-n-v)
    (rotateLoad load) last (by grind) left (by grind) (by grind) (by grind)
  exact ⟨t-n-C,by grind,by grind,by have := rotateTail h; grind⟩

private theorem zeroFirst {xs : List Rat} {b c : Rat} (h : Packs xs b c) : Packs3 xs 0 b c := by
  induction h with
  | nil hb hc => exact .nil (by decide) hb hc
  | left _ ih => exact .middle ih
  | right _ ih => exact .last ih

theorem frozen_first {xs ys : List Rat} {a b c n t : Rat}
    (h : Loads xs a b c) (ha : 0 ≤ a) (hn : a ≤ n) (hb : 0 ≤ b)
    (ht : 1/2 ≤ t ∧ t ≤ 3/5) (sq : SquareTail (t-a-b-c) ys)
    (room : max b (2*t-1+2*(n-a)) ≤ t-a-c) (hc : 0 ≤ c)
    (spec : 3*max b (2*t-1+2*(n-a)) ≤ 2-kappa-2*t-(n-a))
    (off : max b (2*t-1+2*(n-a)) ≤ 2-3*t-2*(n-a)) :
    ∃ B, Refined n a B (t-a-B) ∧ Disperses n a B (t-a-B) ∧
      Packs3 (xs++ys) a B (t-a-B) := by
  let B := max b (2*t-1+2*(n-a))
  have bound := common_window (b:=B) ha hn (by dsimp [B]; grind) (by dsimp [B]; grind)
    ht.2 (by dsimp [B]; grind) spec off ht.1
  have hsq : SquareTail ((B-b)+(t-a-B-c)) ys := by grind
  have tail := zeroFirst (pack_tail (by dsimp [B]; grind : 0 ≤ B-b)
    (by dsimp [B]; grind : 0 ≤ t-a-B-c) hsq)
  exact ⟨B,bound.1,bound.2,prepend_loads h (by grind)⟩

end ThreeBinSub372RoughChowla1Plus1
