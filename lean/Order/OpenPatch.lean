import Order.BoundedGap
import Order.BlockWindow

/-! Reading a free patch of the pinned graph in transported axes.
The read values use a single choice of first spoke at the base. -/
noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)
  {s : G.Sites} {N r : ℕ}

def openAt (s : G.Sites) (N : ℕ) :=
  G.chartAt s N ∧ ∀ v ∈ ball N, (move G.frame v s).1 ∈ G.ext.active

def readPatch (s : G.Sites) (u : b.Space) : Patch :=
  fun v => G.components false u (move G.frame v s)

lemma open_of_depth (hl : 0 < l) (hq : q ≤ 1/100) (tc : TightCoverage q)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (pin : b.K.Nonempty)
    (card : (b.placed p y).card = b.fixed+b.free)
    (hn : 1 ≤ N) (hd : 50*N ≤ G.distance s) :
    G.openAt s N := by
  refine ⟨G.depth_chart hl hq tc fixed pin hn hd,fun v hv => G.positive_active hl fixed card _ ?_⟩
  have nn : (1:ℝ) ≤ N := by exact_mod_cast hn
  have le : (hex v:ℝ) ≤ N := by exact_mod_cast Rec.Fibre.in_ball.mp hv
  linarith only [hd,nn,le,(abs_le.mp (G.distance_gap hl pin s v)).1]

lemma square_in_ball (h : 2*r ≤ N) : Block.square r ⊆ ball N := by
  intro v hv
  simp only [Block.square,mem_product,mem_Ico] at hv
  apply Rec.Fibre.in_ball.mpr
  unfold hex rad
  omega

lemma labels_on {S : Finset Lattice} (openP : G.openAt s N) (sub : S ⊆ ball N) (ne : S.Nonempty) :
    ∃ f : Lattice → Fin b.free, Set.InjOn f ↑S ∧
      ∀ v ∈ S, G.ext.map (f v) = (move G.frame v s).1 := by
  have access (v) (hv : v ∈ S) : ∃ i, G.ext.map i = (move G.frame v s).1 := by
    obtain ⟨i,_,e⟩ := mem_image.mp (openP.2 v (sub hv))
    exact ⟨i,e⟩
  obtain ⟨v,hv⟩ := ne
  let : Nonempty (Fin b.free) := ⟨(access _ hv).choose⟩
  choose! f hf using fun w hw => access w hw
  exact ⟨f,fun w hw z hz eq =>
    openP.1.2 (sub hw) (sub hz) ((hf _ hw).symm.trans
      ((congrArg G.ext.map eq).trans (hf _ hz))),hf⟩

lemma patch_labels (hl : 0 < l) (hr : 0 < r) (fit : 2*r ≤ N) (openP : G.openAt s N) :
    ∃ J : Finset (Fin b.free),
      (∀ i ∈ J, sepDist p (y i) (G.ext.layout.lift s.1) ≤ 4*r*l) ∧
      ∀ u, Swap.Str.mass₂ (Block.square r) (G.readPatch s u) = ∑ i ∈ J, ‖u i‖^2 := by
  have ne : (Block.square r).Nonempty := card_pos.mp (by rw [Block.square_card]; positivity)
  obtain ⟨f,inj,h⟩ := G.labels_on openP (square_in_ball fit) ne
  refine ⟨(Block.square r).image f,?_,fun u => ?_⟩
  · intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    have bound := move_dist G.frame hl s v
    rw [← h v hv,G.ext.positions,p.sep_symm] at bound
    have len : (hex v:ℝ) ≤ 2*r := by
      exact_mod_cast Rec.Fibre.in_ball.mp (square_in_ball (le_refl (2*r)) hv)
    exact bound.trans (mul_le_mul_of_nonneg_right (by linarith only [len]) hl.le)
  rw [sum_image inj]
  unfold Swap.Str.mass₂
  refine sum_congr rfl fun v hv => ?_
  rw [readPatch,components,LinearIsometryEquiv.norm_map,← h v hv,G.at_map]

lemma read_gradient (openP : G.openAt s N) (S : Finset Lattice) (sub : S ⊆ ball N)
    (u : b.Space) :
    Swap.Str.gradient S (G.readPatch s u) ≤ 12*G.gradient false u := by
  let E (k : Fin 6) := S.filter fun v => v+eu k ∈ S
  let D (k : Fin 6) (v : Lattice) := ‖G.readPatch s u (v+eu k)-G.readPatch s u v‖^2
  have bound (k : Fin 6) : ∑ v ∈ E k, D k v ≤ 2*G.gradient false u := by
    refine le_trans ?_ (G.chart_sum false openP.1 (I := E k) id k (Set.injOn_id _)
      (fun v hv => ⟨Rec.Fibre.in_ball.mp (sub (mem_filter.mp hv).1),
        Rec.Fibre.in_ball.mp (sub (mem_filter.mp hv).2)⟩) u)
    refine sum_le_sum fun v _ => ?_
    simp only [D,Vib.edge,id_eq,diff_eq,readPatch,sub_sub_sub_cancel_right]
    exact le_rfl
  unfold Swap.Str.gradient Swap.Str.edges
  rw [sum_filter,sum_product_right]
  simp_rw [← sum_filter]
  refine (sum_le_sum (s := univ) (fun k _ => bound k)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

end Orient.Vib.Pinned.Net
