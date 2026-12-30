import Order.PhysicalCut
import Orient.Swap.Images

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned

variable {b : Record} {p : Period} {x y : b.Space} {t η ε : ℝ} {v : Copies b}

def kept (p : Period) (b : Record) (y : b.Space) (v : Copies b) (t : ℝ) :=
  univ.filter fun e : Bond b => ‖vectorAt p b y v e‖ < 2*t

theorem truncated_row (w : Window) (he : 0 < η) (ht : η ≤ t)
    (choice : Root.LiftChoice p b y v t) (hr : 8*t ≤ p.L)
    (card : (b.placed p x).card = b.fixed+b.free) (sep : separated p η (b.placed p x))
    (rel : b.rel p ε y x) (sm : ε ≤ 1/4) (i : b.Label) :
    |(∑ j, Swap.potential w p (b.pos x i) (b.pos x j)) -
      (∑ j, if (i,j) ∈ kept p b y v t then Gen.V w.m w.n ‖vectorAt p b x v (i,j)‖ else 0)| ≤
        Swap.pairTail w η t := by
  let Y (e : b.Label × Lattice) := b.pos x e.1 + p.shift e.2
  have spaced (e d : b.Label × Lattice) (ne : e ≠ d) : η ≤ ‖Y e - Y d‖ := by
    by_cases eq : e.1 = d.1
    · have diff : e.2 ≠ d.2 := fun h => ne (Prod.ext eq h)
      unfold Y
      rw [eq, add_sub_add_left_eq_sub]
      exact (show η ≤ p.L by linarith only [he, ht, hr]).trans (Root.period_gap diff)
    have apart := Record.apart_of_card card sep e.1 (mem_univ _) d.1 (mem_univ _) eq
    unfold Y
    rw [add_sub_add_comm, ← Swap.shift_sub]
    exact apart.le.trans (p.sep_le _ _ _)
  let f (e : b.Label × Lattice) :=
    if (i,e.1) ∈ kept p b y v t ∧ e.2 = v i e.1 then 0
    else Gen.V w.m w.n ‖Y e - b.pos x i‖
  have away (e) (hf : f e ≠ 0) :
      t ≤ ‖Y e - b.pos x i‖ ∧ f e = Gen.V w.m w.n ‖Y e - b.pos x i‖ := by
    have out : ¬ ((i,e.1) ∈ kept p b y v t ∧ e.2 = v i e.1) :=
      fun h => hf (ite_eq_left h)
    refine ⟨?_, ite_eq_right out⟩
    by_contra! hx
    apply out
    unfold Y at hx
    rw [add_sub_right_comm] at hx
    have dy := Root.near_period (t := 2*t) sm rel i e.1 e.2 (by linarith only [hx])
    have close := choice.2 i e.1 ((p.sep_le _ _ e.2).trans_lt dy)
    rw [Root.copyAt, add_sub_right_comm] at close
    refine ⟨mem_filter.mpr ⟨mem_univ _, close⟩, ?_⟩
    by_contra ne
    have gap := Root.period_gap (p := p) ne
    have sub := norm_sub_le (b.pos y e.1 - b.pos y i + p.shift e.2)
      (b.pos y e.1 - b.pos y i + p.shift (v i e.1))
    rw [add_sub_add_left_eq_sub] at sub
    linarith only [he, ht, hr, gap, sub, dy, close]
  obtain ⟨summ, bound⟩ := Swap.image_sum w he ht Y spaced (b.pos x i) f away
  have expr (j : b.Label) : (∑' u, f (j,u)) = Swap.potential w p (b.pos x i) (b.pos x j) -
      (if (i,j) ∈ kept p b y v t then Gen.V w.m w.n ‖vectorAt p b x v (i,j)‖ else 0) := by
    let c := if (i,j) ∈ kept p b y v t then Gen.V w.m w.n ‖vectorAt p b x v (i,j)‖ else 0
    let g (u : Lattice) := if u = v i j then c else 0
    have hg : Summable g := summable_of_ne_finset_zero (s := {v i j}) fun u hu =>
      ite_eq_right (by simpa using hu)
    have eq : ∑' u, g u = c := by
      rw [tsum_eq_single (v i j) (fun u hu => ite_eq_right hu)]
      simp
    change _ = Swap.potential w p (b.pos x i) (b.pos x j) - c
    rw [eq_sub_iff_add_eq, ← eq, ← (summ.prod_factor j).tsum_add hg]
    refine tsum_congr fun u => ?_
    by_cases hu : u = v i j
    · subst u
      by_cases h : (i,j) ∈ kept p b y v t <;> simp [f, g, c, h, Y, vectorAt, add_sub_right_comm]
    simp [f, g, hu, Y]
  rw [summ.tsum_prod, tsum_fintype] at bound
  simp_rw [expr] at bound
  rw [← sum_sub_distrib]
  exact bound

end Orient.Vib.Pinned
