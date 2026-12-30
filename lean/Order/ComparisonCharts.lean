import Order.FinishCharts
import Order.MatchTori

/-! Common charts for two actual periodic Gibbs measures, uniform in
the regularization index, the top wall, and both periods. -/
noncomputable section
open LJ Real Finset Filter
open scoped Classical
namespace Orient.Vib.Block
open Concrete FinVol Cpl

set_option maxHeartbeats 1600000 in
theorem comparison_charts (w : Window) :
    ∃ B > 0, ∃ N : ℕ, ∀ᶠ a in table w, ∀ U H, Regular a.η H U →
      PlaneNorm a.η U a.normBudget → 0 ≤ a.normBudget → ∀ x ∈ interval a.w,
      ∀ M ≥ N, ∀ L ≥ M, ∀ top n, 8*2^top ≤ M → ∀ t, startMass M ≤ t →
      ChartsAt (regularBase a U top x n (M := L)) (regularBase a U top x n (M := M)) t B := by
  obtain ⟨c,C,hc,_,valid⟩ := Mod.complete_forms w
  obtain ⟨b,hb,comparison⟩ := match_tori w hc
  have radius : 1 ≤ Mod.radius w := by
    have h : 1 < right w := (end_spec w (u := w.hi+1) (by linarith [w.hi_ge,w.he])).1
    have l := Exp.ell_pos (hn w) w.hm (zero_lt_one.trans h)
    unfold Mod.radius
    linarith [show 0 < 10 / Exp.ell w.m w.n (right w) by positivity]
  have rad : ∀ᶠ a in table w, listRadius a = Mod.radius w :=
    table_iff.mpr (.of_forall fun _ => .of_forall fun _ => fun _ _ _ _ _ _ =>
      .of_forall fun _ => .of_forall fun _ _ _ => rfl)
  obtain ⟨N,large⟩ := eventually_atTop.mp ((select_cut radius).and (eventually_ge_atTop 16))
  let B := max b (max (traceFactor c) (max 262144 (1/c)))
  have hi : b ≤ B := le_max_left ..
  have mid : traceFactor c ≤ B := le_trans (le_max_left ..) (le_max_right ..)
  have lim : max 262144 (1/c) ≤ B := le_trans (le_max_right ..) (le_max_right ..)
  have high := (le_max_left _ _).trans lim
  have coef := (div_le_iff₀ hc).mp ((le_max_right _ _).trans lim)
  refine ⟨B,hb.trans_le hi,N,?_⟩
  filter_upwards [valid,comparison,rad] with a form h eq
  intro U H reg norm hd x hx M m L le top n big t ht
  obtain ⟨⟨d,many,size,zero,half,step⟩,hm⟩ := large M m
  have mp : 0 < M := by omega
  have pt : 0 < t := lt_of_lt_of_le (by unfold startMass; positivity) ht
  have left := form U H reg norm x hx L (by omega)
  have right := form U H reg norm x hx M (by omega)
  refine finish_charts left right hm le ht pt top n mid coef many size zero half
    (fun j hj => (step j hj).1) ?_
  intro j hj k f s v i l a₁ a₂
  obtain ⟨inc,r,hr,room,gap,ζ,unit,one,safe,lip⟩ := step j hj
  rw [← eq] at room gap safe radius
  let D := collar M (j+1)
  have half' := half (j+1)
  have len : patchSize M+2*margin M (j+1) ≤ M := by have := (scale_bounds hm).1; omega
  have count : D.card ≤ M^2 := collar_count hm half'
  let p : Frame D L := ⟨i,enlarged_fits (len.trans le)⟩
  let q : Frame D M := ⟨l,enlarged_fits len⟩
  obtain ⟨A,ha,F,G,V,W,fp,gp,vp,wp,agree⟩ := h B hi U H reg norm hd x hx left right mp le ht pt
    top n big count inc p q j r radius hr room gap ζ one safe lip
  have mass := (Mod.large_mass mp ht).1
  let P := left.chart top n pt (Mod.embed s)
  let Q := right.chart top n pt (Mod.embed v)
  have count' : ((D.card*2:ℕ):ℝ) ≤ B*M^2 := by
    have c' : (D.card:ℝ) ≤ (M:ℝ)^2 := by exact_mod_cast count
    push_cast
    rw [mul_comm]
    exact mul_le_mul (by linarith : 2 ≤ B) c' (by positivity) (by linarith)
  refine ⟨⟨D.card*2,count',coord D f,fun _ => 0,cutoff D ζ,fun _ => unit _,
    rootLevel M+1,sliceDir M (margin M (j+1)) f,expand_coord f,
    ?_,?_,?_,⟨F,G,fp,gp⟩,⟨V,W,vp,wp⟩,A,ha,?_⟩⟩
  · exact fun d m j =>
      ⟨slice_dual left hm le half' ht pt top n a₁ mid d (mem_range.mp m) j,
       slice_dual right hm le_rfl half' ht pt top n a₂ mid d (mem_range.mp m) j⟩
  · exact fun z d m => (detail_bound hm half' f P Q mass high z d (mem_range.mp m)).1
  · exact fun z d m => (detail_bound hm half' f P Q mass high z d (mem_range.mp m)).2
  intro z
  obtain ⟨e₁,e₂,e₃⟩ := frame_chart p q left right a₁ a₂ pt top n z
  rw [e₁,e₂,e₃ _ inc _ mass]
  exact agree z

end Orient.Vib.Block
