import Orient.Swap.Loc.Orbit
import Orient.Swap.Loc.Physical

/-! Exact normalization of a fully regular patch and independence of
the first spoke for purposes of strict wall feasibility. -/
noncomputable section
open LJ LJ.Local Set Orient.Concrete
open scoped Classical
namespace Orient.Swap

variable {a : Params} {p : Period} {X : Cloud} {F G : Patch} {x : Plane} {s k : ℕ}
  {m : ℝ}

lemma full_orbit (sc : SpokeScale (wider a)) (ht : 0 < a.τ)
    (hm : m ∈ Ioc (0:ℝ) (K₀ a)) (sep : separated p a.η X) (hL : a.η ≤ p.L)
    (h : FullPatch a m s (support p X) x F)
    (g : G ∈ placements (support p X) x s) (b : factor (support p X) m a.τ s G ≠ 0) :
    ∃ i, G = spun s F i := by
  have zero : hex 0 ≤ 4*s := by simp [hex,rad]
  have pos := Finset.prod_ne_zero_iff.mp b 0 (ball_mem.mpr zero)
  have a₀ : 2*a.τ ≤ 1/50 := sc.1
  have star := star_radii hm.1 (by linarith) a₀ pos 0
  have gp : 0 < factor (support p X) m a.τ s G := lt_of_le_of_ne
    (Finset.prod_nonneg (fun _ _ => (star_range ..).1)) (Ne.symm b)
  have mem := (chart_step sc ht hm g gp).2 _ (spoke_mem (ball_mem.mpr zero) 0)
  have same : G 0 = F 0 := g.1.trans h.root.symm
  rw [same] at star
  obtain ⟨i,e⟩ := star_exhaust hm.1 (h.stars 0 zero |>.trans_ne one_ne_zero) mem star.1 star.2
  simp only [zero_add] at e
  exact ⟨i,first_determines sc ht hm sep hL g gp (spun_mem h i)
    (zero_lt_one.trans_eq (spun_one h i).symm) (by rw [spun_first,e])⟩

theorem full_gate (sc : SpokeScale (wider a)) (ht : 0 < a.τ)
    (hm : m ∈ Ioc (0:ℝ) (K₀ a)) (sep : separated p a.η X) (hL : a.η ≤ p.L)
    (h : FullPatch a m s (support p X) x F) : gateOn (support p X) m a.τ x s = 1 := by
  let I := placements (support p X) x s
  let f := fun i => (⟨_,spun_mem h i⟩ : I)
  have inj : Function.Injective f := fun i j e => spun_inj h (congrArg Subtype.val e)
  have count : (∑' Y : I, factor (support p X) m a.τ s Y.val) = 6 := by
    rw [tsum_eq_sum (s := Finset.univ.image f),Finset.sum_image inj.injOn]
    · simp only [f,spun_one h,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
      norm_num
    intro Y hy
    by_contra b
    obtain ⟨i,e⟩ := full_orbit sc ht hm sep hL h Y.property b
    exact hy (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,Subtype.ext e.symm⟩)
  rw [gateOn,count]
  norm_num

lemma full_chart (sc : SpokeScale (wider a)) (ht : 0 < a.τ)
    (hm : m ∈ Ioc (0:ℝ) (K₀ a)) (sep : separated p a.η X) (hL : a.η ≤ p.L)
    (h : FullPatch a m s (support p X) x F) :
    ∃ i, chart (support p X) m a.τ x s = spun s F i := by
  unfold chart
  dsimp only
  split
  next e => exact full_orbit sc ht hm sep hL h e.choose_spec.1 e.choose_spec.2.1.ne'
  next e =>
    let first := fun Y : Patch => toLex (Y (1,0) 0, Y (1,0) 1)
    obtain ⟨i,_,least⟩ := Finset.exists_min_image Finset.univ (fun i => first (spun s F i))
      Finset.univ_nonempty
    exfalso
    refine e ⟨_,spun_mem h i,zero_lt_one.trans_eq (spun_one h i).symm,fun Y g b => ?_⟩
    obtain ⟨j,rfl⟩ := full_orbit sc ht hm sep hL h g b.ne'
    exact least _ (Finset.mem_univ j)

lemma chart_covers (sc : SpokeScale (wider a)) (ht : 0 < a.τ)
    (hm : m ∈ Ioc (0:ℝ) (K₀ a)) (sep : separated p a.η X) (hL : a.η ≤ p.L)
    (h : FullPatch a m (2^k) (support p X) x F) :
    ∀ y ∈ lengths F 0 k, y ∈ lengths (chart (support p X) m a.τ x (2^k)) 0 k := by
  obtain ⟨i,e⟩ := full_chart sc ht hm sep hL h
  rw [e]
  refine aligned_lengths (i := -i) (b := 0) ?_
  intro u hu
  rw [aligned,zero_add,add_zero,spun,turn_hex,ite_eq_left (by omega)]
  exact congrArg F (by simpa using (turn_cancel (-i) u).symm)

end Orient.Swap
