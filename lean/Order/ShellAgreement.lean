import Order.ShellReach

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Rec
open Concrete Code

lemma walk_spoke {R : ℕ} {v : Lattice} (hv : ringZone R v) (k : Fin 6) :
    walkZone R (v+eu k) := by
  have := Swap.spoke_rad v k
  unfold walkZone shell
  unfold ringZone at hv
  omega

lemma glued_ring {r : Run} {i j : ℕ} {p : Period} {X : Cloud} {N : ℕ → Finset Plane}
    {P : Patch} {c : Plane}
    (D : Fibre.Ready r j) (hr : LargeR r.a) (hx : r.admissible j p X)
    (net : Hierarchy p (step r j) (active r j p X) N)
    (mem : (i,c) ∈ allRings r j p X N)
    (site : ∀ v, walkZone (r.a.R i) v → P v ∈ support p X ∧
      alongBand (r.a.R i) (r.spacing j) c (P v))
    (fans : ∀ v, walkZone (r.a.R i) v → (∀ k, walkZone (r.a.R i) (v+eu k)) →
      Fibre.Spokes (r.spacing j) (P v) (Fibre.fan P v) 0.003) :
    ringPatch r j p X i c P ∧ ∀ v, ringZone (r.a.R i) v → ‖P v-c‖ ≤ p.L/10 := by
  obtain ⟨hij,hc⟩ := in_rings.mp mem
  have hb : 1 < r.a.B := D.valid.2.2.2.2.2.2.2.2.2.2.2.2.1
  have big := large_walk hr i
  have pos := spacing_pos hx
  have range (v) (h : ringZone (r.a.R i) v) := shell_range D hx hij (site v (zone_walk big h)).2
    (y := P v) (by rw [sub_self,norm_zero]; positivity)
  refine ⟨fun v hv => ?_,fun v hv => (range v hv).2.2⟩
  have inside := zone_walk big hv
  obtain ⟨lo,hi,_⟩ := range v hv
  have m := (site v inside).1
  obtain ⟨a,ha,ea⟩ := support_wrap m
  have dist : sepDist p c a.1 = sepDist p c (P v) := by
    rw [ea,← p.sep_wrap c (p.wrap _),p.wrap_eq (p.wrap_spec _).1,p.sep_wrap]
  have good := (clean_band hx hb hr net hij.le hc a ha (by linarith only [lo,dist,net.pos i])
    (by linarith only [hi,dist,net.pos i])).2.2
  rw [ea] at good
  have t := D.frozen hx 0
  exact ⟨m,lo,hi,Fibre.cyclic_of_short pos (unwrapped_good m good)
    (by linarith only [t.hi,t.small]) ((fans v inside (walk_spoke hv)).weaken pos)
    (fun k => (site _ (walk_spoke hv k)).1)⟩

lemma glued_seed {R s : ℕ} {S : Set Plane} {l : ℝ} {v : Lattice} {P Y : Patch}
    (hr : 1000000 ≤ R) (hl : 0 < l) (hv : readZone R v) (size : s ≤ walkRadius R)
    (seed : Fibre.Frame S l s Y)
    (site : ∀ x, walkZone R x → P x ∈ S)
    (fans : ∀ x, walkZone R x → (∀ k, walkZone R (x+eu k)) →
      Fibre.Spokes l (P x) (Fibre.fan P x) 0.003)
    (first : P v = Y 0) (second : P (v+(1,0)) = Y (1,0)) :
    ∀ x ∈ Concrete.ball (2*s), P (v+x) = Y x := by
  have near (x) (hx : x ∈ Concrete.ball (4*s+1)) : walkZone R (v+x) := by
    apply walk_inner hr hv
    rw [add_sub_cancel_left]
    exact (Fibre.in_ball.mp hx).trans (by omega)
  let U := fun x => P (v+x)
  have spokes (x) (hx : x ∈ Concrete.ball (4*s)) :
      Fibre.Spokes l (U x) (Fibre.fan U x) 0.01 := by
    have fan : Fibre.fan U x = Fibre.fan P (v+x) := by
      funext k
      simp only [U,Fibre.fan,add_assoc]
    rw [fan]
    refine (fans _ (near x (Fibre.in_ball.mpr (Nat.le_succ_of_le (Fibre.in_ball.mp hx))))
      (fun k => ?_)).weaken hl
    rw [add_assoc]
    exact near _ (Fibre.step_mem hx k)
  intro x hx
  exact seed.continue_of hl (X := U) (fun z hz => site _ (near z hz)) spokes
    (by simpa only [U,add_zero] using first) second x
    (Fibre.in_ball.mpr ((Fibre.in_ball.mp hx).trans (by omega)))

end Orient.Rec
