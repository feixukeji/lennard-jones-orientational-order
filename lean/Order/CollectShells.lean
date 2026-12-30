import Order.PhysicalCut

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q R t T : ℝ} (G : Net b p y l q)
  {v : Copies b}

theorem collect_shells (hT : 0 < T) {m : ℕ} (stop : 2*t ≤ T*2^m)
    (cap : ∀ e ∈ bonds p b y v t, G.multiplicity R t e ≤ 6)
    (cover : ∀ e ∈ bonds p b y v t, G.multiplicity R t e < 6 → T ≤ ‖vectorAt p b y v e‖)
    (a : Params) (u : b.Space) :
    extras a p y m (G.missing v R t T) u =
      (∑ e ∈ bonds p b y v t, G.uncovered R t e * term a p b y v u e)/2 := by
  simp only [extras,Shell.energy,missing,sum_filter]
  rw [← sum_div,sum_comm]
  congr 1
  refine sum_congr rfl fun e he => ?_
  let x := ‖vectorAt p b y v e‖
  let w := G.uncovered R t e * term a p b y v u e
  change (∑ k ∈ range m, if G.multiplicity R t e < 6 ∧
    x ∈ Set.Ico (T*2^k) (2*(T*2^k)) then w else 0) = w
  rcases (cap e he).lt_or_eq with lt|eq
  · have lo : T ≤ x := cover e he lt
    have hi : x < T*2^m := (mem_filter.mp he).2.2.2.trans_le stop
    let F (k : ℕ) := if x < T*2^k then w else 0
    simp only [lt,true_and,Set.mem_Ico]
    calc
      _ = ∑ k ∈ range m, (F (k+1) - F k) := by
        refine sum_congr rfl fun k _ => ?_
        unfold F
        rw [show T*2^(k+1) = 2*(T*2^k) by rw [pow_succ]; ring]
        by_cases h : x < T*2^k
        · have upper : x < 2*(T*2^k) := by
            linarith only [h,show 0 < T*2^k by positivity]
          simp [h,h.not_ge,upper]
        simp [h,not_lt.mp h]
      _ = F m - F 0 := sum_range_sub F m
      _ = w := by simp [F,hi,lo.not_gt]
  · have zero : G.uncovered R t e = 0 := by norm_num [uncovered,eq]
    simp [w,zero]

end Orient.Vib.Pinned.Net
