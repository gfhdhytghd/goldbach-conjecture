import AquilaAdditiveEnergyLiLiu1Plus1.Energy

namespace Aquila.Energy
open Std Lean.Grind

/-- Exponents in the formal expansion of a Riesz product; the flag records
selection of at least one nonconstant character. -/
def words : List Int → List (Int × Bool)
  | [] => [(0,false)]
  | a::l =>
    let tail := words l
    tail ++ (tail.map fun w => (w.1+a,true)) ++ (tail.map fun w => (w.1-a,true))

theorem word_span {p : Int} {l : List Int} {v : Int} {used : Bool}
    (h : (v,used)∈words l) (k : Int) : Span p l (v+k*p) := by
  induction l generalizing v used with
  | nil =>
    simp only [words,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    simpa [h.1] using Span.nil (p:=p) k
  | cons a l ih =>
    simp only [words,List.mem_append,List.mem_map] at h
    rcases h with (keep | plus) | minus
    · exact .keep (ih keep)
    · obtain ⟨⟨w,b⟩,hw,eq⟩ := plus
      have e := congrArg Prod.fst eq
      have align : v+k*p=(w+k*p)+a := by simp at e; omega
      rw [align]; exact .plus (ih hw)
    · obtain ⟨⟨w,b⟩,hw,eq⟩ := minus
      have e := congrArg Prod.fst eq
      have align : v+k*p=(w+k*p)-a := by simp at e; omega
      rw [align]; exact .minus (ih hw)

theorem span_neg {p v : Int} {l : List Int} (h : Span p l v) : Span p l (-v) := by
  induction h with
  | nil k => simpa [Int.neg_mul] using Span.nil (p:=p) (-k)
  | keep _ ih => exact .keep ih
  | @plus a x xs _ ih =>
    have id : -(x+a)= -x-a := by omega
    rw [id]; exact .minus ih
  | @minus a x xs _ ih =>
    have id : -(x-a)= -x+a := by omega
    rw [id]; exact .plus ih

/-- Not even a wrapped-around signed relation survives dissociation.
After applying cyclic orthogonality this leaves only the all-constant term. -/
theorem nonconstant_frequency {p v : Int} {l : List Int} (ind : Independent p l)
    (word : (v,true) ∈ words l) : ¬ p ∣ v := by
  intro dvd
  induction l generalizing v with
  | nil => simp [words] at word
  | cons a l ih =>
    rcases ind with ⟨fresh,di⟩
    obtain ⟨k,eq⟩ := dvd
    simp only [words,List.mem_append,List.mem_map] at word
    rcases word with (keep | plus) | minus
    · exact ih di keep ⟨k,eq⟩
    · obtain ⟨⟨w,b⟩,hw,he⟩ := plus
      have e := congrArg Prod.fst he
      have sp := span_neg (word_span (p:=p) hw (-k))
      apply fresh
      have align : -(w + -k*p)=a := by simp at e; grind
      rwa [align] at sp
    · obtain ⟨⟨w,b⟩,hw,he⟩ := minus
      have e := congrArg Prod.fst he
      have sp := word_span (p:=p) hw (-k)
      apply fresh
      have align : w + -k*p=a := by simp at e; grind
      rwa [align] at sp

theorem trivial_term_once (l : List Int) :
    ((words l).filter (fun w => !w.2))=[(0,false)] := by
  induction l with
  | nil => decide
  | cons a l ih =>
    have clear (f : Int×Bool→Int) (w : List (Int×Bool)) :
        ((w.map fun t => (f t,true)).filter (fun t => !t.2))=[] := by
      induction w <;> simp_all
    simp only [words,List.filter_append,ih,clear,List.append_nil]

theorem constant_words_mod (p : Int) (l : List Int) (ind : Independent p l) :
    ((words l).filter (fun w => decide (p ∣ w.1)))=[(0,false)] := by
  rw [← trivial_term_once l]
  apply List.filter_congr
  intro w hw
  rcases w with ⟨v, f⟩
  cases f with
  | true => simp [nonconstant_frequency ind hw]
  | false =>
    have h : (v,false) ∈ (words l).filter (fun w => !w.2) := List.mem_filter.mpr ⟨hw,rfl⟩
    rw [trivial_term_once] at h
    have hv : v=0 := by simpa using h
    simp [hv]

theorem riesz_constant_coefficient {R : Type} [Semiring R] (p : Int) (l : List Int)
    (ind : Independent p l) (weight : Int×Bool→R) (one : weight (0,false)=1) :
    sumF ((words l).filter (fun w => decide (p ∣ w.1))) weight=1 := by
  rw [constant_words_mod p l ind]
  simp only [sumF,one]
  grind

theorem signed_spectrum_at_17 : Independent 17 [2] ∧ ∀ r ∈ [0,2,15], Span 17 [2] r := by
  have mult {x} (h : Span 17 [] x) : ∃ k, x=k*17 := by
    cases h with | nil k => exact ⟨k,rfl⟩
  refine ⟨⟨?_,trivial⟩,?_⟩
  · intro h
    obtain ⟨k,hk⟩ := mult h
    omega
  · intro r hr
    simp at hr
    rcases hr with rfl | rfl | rfl
    · exact word_span (l:=[2]) (v:=0) (used:=false) (by decide) 0
    · exact word_span (l:=[2]) (v:=2) (used:=true) (by decide) 0
    · exact word_span (l:=[2]) (v:= -2) (used:=true) (by decide) 1

theorem quarter_budget (n : Nat) : (n^3)*n=n^4 := by simp [Nat.pow_succ]
end Aquila.Energy
