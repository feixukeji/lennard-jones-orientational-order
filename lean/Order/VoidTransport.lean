import Orient.Rec.Fibre.Shared

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Rec
open Concrete Code

theorem void_transport {b : Record} {p : Period} {x : b.Space} {ε l : ℝ} {c w : Plane}
    (hl : 0 < l) (he : 0 ≤ ε) (small : ε ≤ 1/1000) (hc : c ∈ univ.image b.pin)
    (rel : b.rel p ε b.lift x)
    (hole : ∀ a ∈ b.placed p b.lift, 4*l ≤ sepDist p w a.1) :
    ∃ v : Plane, |sepDist p c v - sepDist p c w| ≤ (1/100:ℝ)*sepDist p c w ∧
      ∀ a ∈ b.placed p x, 3*l ≤ sepDist p v a.1 := by
  obtain ⟨m,_,hm⟩ := mem_image.mp hc
  let Y := b.pos b.lift
  let δ (i : b.Label) := b.pos x i - Y i
  have wrap (z y : Plane) : sepDist p z (p.wrap y) = sepDist p z y := by
    rw [← p.sep_wrap z (p.wrap y),p.wrap_eq (p.wrap_spec y).1,p.sep_wrap]
  rw [Record.placed_eq] at hole
  have far (i : b.Label) : 4*l ≤ sepDist p w (Y i) := by
    have h := hole (b.particle p b.lift i) (mem_image_of_mem _ (mem_univ i))
    simpa only [Record.particle,wrap,Y] using h
  have diff (i h : b.Label) : ‖δ i - δ h‖ ≤ ε * sepDist p (Y i) (Y h) := by
    rcases he.eq_or_lt with rfl | ep
    · simpa only [zero_mul] using rel i h 0
    rw [← div_le_iff₀' ep]
    apply le_ciInf
    intro k
    exact (div_le_iff₀' ep).mpr (rel i h k)
  obtain ⟨u,_,nearest⟩ := (univ : Finset b.Label).exists_min_image
    (fun i => sepDist p w (Y i)) ⟨.inl m,mem_univ _⟩
  have move (i : b.Label) : ‖δ u - δ i‖ ≤ (1/100:ℝ)*sepDist p w (Y i) := by
    have dist : sepDist p (Y u) (Y i) ≤ 2*sepDist p w (Y i) := by
      refine (p.sep_triangle _ w _).trans ?_
      rw [p.sep_symm (Y u) w,two_mul]
      exact add_le_add (nearest i (mem_univ _)) le_rfl
    refine (diff u i).trans ((mul_le_mul_of_nonneg_left dist he).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [small]) (p.sep_nonneg ..)
  let v := w + δ u
  refine ⟨v,?_,?_⟩
  · have fixed := move (.inl m)
    rw [show δ (.inl m) = 0 from sub_self (b.pin m),sub_zero,
      show Y (.inl m) = c from hm,p.sep_symm w c] at fixed
    have drift : sepDist p v w ≤ (1/100:ℝ)*sepDist p c w := by
      refine (p.sep_le_norm _ _).trans ?_
      rwa [show v-w = δ u from add_sub_cancel_left _ _]
    have forward := p.sep_triangle c w v
    rw [p.sep_symm w v] at forward
    rw [abs_le]
    constructor <;> linarith only [forward,p.sep_triangle c v w,drift]
  rw [Record.placed_eq]
  intro a ha
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  change 3*l ≤ sepDist p v (p.wrap (b.pos x i))
  rw [wrap]
  have same : sepDist p v (Y i + δ u) = sepDist p w (Y i) := by
    simp only [v,sepDist,add_sub_add_right_eq_sub]
  have err : sepDist p (b.pos x i) (Y i + δ u) ≤ (1/100:ℝ)*sepDist p w (Y i) := by
    refine (p.sep_le_norm _ _).trans ?_
    rw [norm_sub_rev,show Y i + δ u - b.pos x i = δ u - δ i by unfold δ; abel]
    exact move i
  have tri := p.sep_triangle v (b.pos x i) (Y i + δ u)
  rw [same] at tri
  linarith only [tri,err,far i,hl]

end Orient.Rec
