import Order.CropChart
import Order.DiscRoom

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib
open Concrete

def discLevel (B : ℝ) (k : ℕ) := Nat.clog 2 ⌈2*B⌉₊+k
def discRadius (B : ℝ) (k : ℕ) := 8*((2^discLevel B k:ℕ):ℝ)
def listDepth (B l : ℝ) := 200*B*l
def interiorSites (p : Period) (b : Record) (y : b.Space) (B l : ℝ) (k : ℕ) :=
  (shallow p b y (listDepth B l*2^k))ᶜ

theorem choose_frame {b : Record} {p : Period} {y : b.Space} {l q B : ℝ}
    (f : Fans b p y l) (hl : 0 < l) (hb : 5 ≤ B) (k : ℕ) (tc : TightCoverage q)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j)))
    (lab : Fans.Labels (b := b) (p := p) (y := y))
    (small : ∀ i, (f i).tolerance ≤ 1/100)
    (good : ∀ i, Good l q (lifted b p y) (p.wrap (y i)))
    (i : Fin b.free) (hi : i ∈ interiorSites p b y B l k) :
    ∃ c : AtRoot p b y l (discRadius B k) i,
      Nonempty (DiscFrame c f) ∧ ∃ e : AtRoot p b y l (Root.chartSize B k) i,
        ∀ v ∈ offsets (B*2^k), e.atIndex v = c.atIndex v := by
  have bp : 0 < B := by linarith
  have scale : 5 ≤ B*2^k :=
    hb.trans (le_mul_of_one_le_right bp.le (one_le_pow₀ (by norm_num)))
  obtain ⟨lo,hiN⟩ := Rec.Fibre.Mesh.window_size hb k
  have lower : 16*(B*2^k) ≤ discRadius B k := by
    unfold discRadius discLevel
    linarith only [lo]
  have upper : discRadius B k ≤ 40*(B*2^k) := by
    unfold discRadius discLevel
    linarith only [hiN]
  have hu : 10 ≤ discRadius B k := by linarith only [scale, lower]
  have deep : i ∉ shallow p b y (5*discRadius B k*l) := by
    have depth : 5*discRadius B k*l ≤ listDepth B l*2^k := by
      unfold listDepth
      linarith only [mul_le_mul_of_nonneg_right upper hl.le]
    intro h
    obtain ⟨x,hx,close⟩ := (mem_filter.mp h).2
    exact (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _, x, hx, close.trans_le depth⟩)
  have root : y i ∈ lifted b p y := by
    obtain ⟨v,hv⟩ := (wrap_spec p (y i)).2
    rw [hv]
    exact (lift_shift _ _ _ _).mpr (good i).1
  have stars : ∀ z ∈ disc (p.lift (points (b.placed p y))) (y i) l (4*discRadius B k),
      Good l q (lifted b p y) z := by
    intro z hz
    obtain ⟨j,v,rfl⟩ := free_in_disc hl (by linarith : 0 < discRadius B k) fixed deep hz
    exact good_shift (good j) v
  obtain ⟨c,tight⟩ := tc (p.lift (points (b.placed p y))) (y i) l _ hl hu root stars
  refine ⟨c, disc_frame hl hu c fixed deep f lab small, ?_⟩
  have pos : 0 < Root.chartSize B k := by unfold Root.chartSize; positivity
  have fit : Root.chartSize B k ≤ discRadius B k := by
    unfold Root.chartSize
    linarith only [scale, lower]
  have size : discRadius B k ≤ 20*Root.chartSize B k := by
    unfold Root.chartSize
    linarith only [upper]
  obtain ⟨e,_,agree⟩ := crop_chart hl pos fit size c tight
  refine ⟨e, fun v hv => agree v ?_⟩
  unfold Root.chartSize
  linarith only [((offsets_iff _ _).mp hv).2, scale]

end Orient.Vib
