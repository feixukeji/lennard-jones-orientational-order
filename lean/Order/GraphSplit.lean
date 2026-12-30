import Order.GraphTail

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

variable {b : Record} {p : Period} {y : b.Space} {l q r R T : ℝ} (G : Net b p y l q)
    {m n L : ℕ} {a : Params}

lemma split_graph (big : R ≤ 2^n/(2*l)) (small : r ≤ 2^n/(2*l)) (cut : r ≤ 2^n)
    (hb : 1 ≤ listRadius a) (room : 8*listRadius a*r ≤ L)
    (U : Correction) (v : Copies b) (k : ℕ) (I : Finset (TestIndex b m)) (z : InputVec b) :
    G.lattice (G.smoothEnergy false a U R T v n) a k I z =
      G.shortPart a U R r (Mod.shortLevels a L r) z +
        (∑ i ∈ nearTests I r, G.fee a k i z) + G.outerEnergy a U R r n k I z := by
  have sub : offsets r ⊆ offsets (2^n/(2*l)) := by
    intro x hx
    obtain ⟨ne,le⟩ := (offsets_iff _ _).mp hx
    exact (offsets_iff _ _).mpr ⟨ne,le.trans small⟩
  have levels : (range (n+1)).filter (fun j => (2:ℝ)^j < r) = Mod.shortLevels a L r := by
    ext j
    rw [mem_filter,mem_range,Mod.short_index hb room]
    refine ⟨And.right,fun hj => ⟨Nat.lt_succ_of_le ?_,hj⟩⟩
    exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp (hj.le.trans cut)
  have splitLists : G.lists false a U (n+1) ((flatten b).symm z) =
      (∑ j ∈ Mod.shortLevels a L r, G.groupAt a U j z) +
        ∑ j ∈ outerLists r n, G.groupAt a U j z := by
    rw [lists,sum_div]
    change (∑ j ∈ range (n+1), G.groupAt a U j z) = _
    rw [← sum_filter_add_sum_filter_not (range (n+1)) (fun j => (2:ℝ)^j < r),levels]
    simp only [not_lt,outerLists]
  have near : G.shortPairs a R r z =
      ∑ x ∈ offsets r, (∑ i ∈ G.pairRoots R x, G.pairTerm a i x z)/12 := by
    rw [shortPairs,sum_div]
  have walls : nearTests I r ⊆ I := filter_subset _ _
  rw [lattice,Net.smoothEnergy,model,G.pairs_sum big,splitLists,← sum_sdiff sub,
    ← sum_sdiff walls,shortPart,near,outerEnergy,outerPairs]
  abel

end Orient.Vib.Pinned.Net
