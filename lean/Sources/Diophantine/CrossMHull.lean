import DotsCrossHBeam
import DotsCTPassage

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace DotsLift.CrossPrime.Triad.Horizontal
open AstraSelmer (Γ Ω ι Quad Cuts resGal)
open G5.AstraOnePlace DotsCT.Block DotsCT.Repair
open DotsCT.Horizontal (Hull takePair take_high take_all take_glide hull shear)
open DotsLift.CrossPrime.Triad.Artin
open DotsCurve.Tower Filter DotsLift.CrossPrime.Triad.Residual
open AstraTame (bits)
open scoped Classical Topology
variable {K:Type} [Field K] [CharZero K] {m D:K} {h a b n:ℕ}
    {ξ:Γ K→*Digit h} {χ:Quad K} {I:Set (Γ K)} {F:K→+*ℚ_[2]}

variable (hm:m≠0) (hl:m≠D) (hd:D≠0)
def basis : Residual.fiber m D ≃+ ZMod 2 × ZMod 2 :=
  AddEquiv.ofBijective (Residual.frame hm hl hd) (Repair.frame_bijective hm hl hd)

def draw (i:ℕ) : Hull→+Residual.fiber m D :=
  (basis hm hl hd).symm.toAddMonoidHom.comp (takePair i)

theorem draw_read (i:ℕ) (x:Hull) :
    basis hm hl hd (draw hm hl hd i x)=takePair i x:=
  AddEquiv.apply_symm_apply _ _

theorem draw_deep (x:Hull) {i:ℕ} (hi:8 ≤ i) : draw hm hl hd i x=0:=by
  apply (basis hm hl hd).injective
  rw [draw_read,take_high x hi,map_zero]

theorem draw_move (hχ:∀σ,bits χ σ=0) (g:Γ K) (x:Hull) (i:ℕ) :
    basis hm hl hd (Residual.move g (draw hm hl hd i x))=
      shear (bits χ g) (takePair i x):=by
  rw [Residual.move_fixed hm hl hd,draw_read,hχ]
  apply Prod.ext
  · change (takePair i x).1 = (takePair i x).1+0*(takePair i x).2
    rw [zero_mul,add_zero]
  rfl

theorem draw_roll (h₈:1+8≤h) (hχ:∀σ,bits χ σ=0) (g:Γ K) (x:Hull) (i:ℕ) (hb:7≤b) :
    draw hm hl hd i (hull ξ χ h₈ g x)=
      ∑j∈Finset.range (b+1),(DotsLift.CrossPrime.Triad.Artin.project ξ g).choose j •
        Residual.move g (draw hm hl hd (i+j) x):=by
  apply (basis hm hl hd).injective
  rw [draw_read,take_glide h₈ g x i hb,map_sum]
  exact Finset.sum_congr rfl fun j _=>by rw [map_nsmul,draw_move hm hl hd hχ]; rfl

def tile (x:Hull) : Board m D :=
  fun i j=>if j=0 then (draw hm hl hd i x).val else 0

theorem tile_zero : tile hm hl hd 0=0:=by
  funext i j
  simp [tile]

theorem tile_injective : Function.Injective (tile hm hl hd):=by
  intro x y e
  apply take_all
  intro i
  have eq:draw hm hl hd i x=draw hm hl hd i y:=by
    apply Subtype.ext
    simpa only [tile,ite_true] using congrFun (congrFun e i) 0
  rw [←draw_read hm hl hd,←draw_read hm hl hd i y,eq]

theorem tile_two (x:Hull) (i j:ℕ) : (2:ℕ) • tile hm hl hd x i j=0:=by
  unfold tile
  split
  · rw [two_smul]
    exact (draw hm hl hd i x).property
  exact smul_zero _

theorem tile_add (x y:Hull) :
    tile hm hl hd (x+y)=tile hm hl hd x+tile hm hl hd y:=by
  funext i j
  rw [Pi.add_apply,Pi.add_apply,tile,tile,tile]
  split
  · exact congrArg Subtype.val (map_add (draw hm hl hd i) x y)
  exact (zero_add _).symm

theorem tile_wave (h₈:1+8≤h) (hχ:∀σ,bits χ σ=0) (g:Γ K) (x:Hull)
    (v:Γ K→ℕ) (n:ℕ) (hb:7≤b) :
    tile hm hl hd (hull ξ χ h₈ g x)=
      wave (DotsLift.CrossPrime.Triad.Artin.project ξ) v b n g (tile hm hl hd x):=by
  funext i j
  rw [wave_apply]
  have he (k:ℕ) :
      (∑l∈Finset.range (n+1),(v g).choose l •
        act m D g (tile hm hl hd x (i+k) (j+l)))=
        act m D g (tile hm hl hd x (i+k) j):=by
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos n)),
      Nat.choose_zero_right,one_smul,Nat.add_zero]
    intro l _ hl'
    rw [tile,ite_eq_right (show ¬j+l=0 by omega),Artin.act_zero]
    change (v g).choose l • (0 : Geom m D) = (0 : Geom m D)
    simp
  simp only [he]
  by_cases hj:j=0
  · subst j
    have he':=congrArg (Residual.fiber m D).subtype (draw_roll (ξ:=ξ) hm hl hd h₈ hχ g x i hb)
    rw [map_sum] at he'
    simp only [map_nsmul] at he'
    simp only [tile,ite_true]
    exact he'
  simp only [tile,ite_eq_right hj,Artin.act_zero]
  exact (Finset.sum_eq_zero fun _ _ => smul_zero _).symm

variable (h₈:1+8≤h) (hχ:∀σ,bits χ σ=0)
    (x:DotsCT.Block.First (placed I F) (hull ξ χ h₈))

def launch (v:Γ K→ℕ) (n:ℕ) (ha:0<a) (hb:7≤b) :
    Cell m D (DotsLift.CrossPrime.Triad.Artin.project ξ) v I F a b n :=
  ⟨fun g=>tile hm hl hd (x.val g),by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro g i j
      rw [show (2:ℕ)^a=2^(a-1)*2 by rw [←pow_succ,Nat.sub_add_cancel ha],
        mul_smul,tile_two,smul_zero]
    · intro g i j hij
      by_cases hj:j=0
      · simp [tile,draw_deep hm hl hd (x.val g) (show 8 ≤ i by omega)]
      simp only [tile,ite_eq_right hj]
    · intro i j g
      filter_upwards [x.property.1.near g] with f hf
      exact congrArg (fun w=>tile hm hl hd w i j) hf
    · intro g hg
      exact (congrArg (tile hm hl hd) (x.property.1.vanish (show g∈(placed I F).outside from Or.inl hg))).trans (tile_zero hm hl hd)
    · intro g
      exact (congrArg (tile hm hl hd) (x.property.1.strict (resGal F g) ⟨g,rfl⟩)).trans (tile_zero hm hl hd)
    intro g f
    have h₁:x.val g+hull ξ χ h₈ g (x.val f)-x.val (g*f)=0:=
      congrFun (congrFun x.property.2 g) f
    change tile hm hl hd (x.val (g*f)) = tile hm hl hd (x.val g) + wave (DotsLift.CrossPrime.Triad.Artin.project ξ) v b n g (tile hm hl hd (x.val f))
    rw [←sub_eq_zero.mp h₁,tile_add,tile_wave hm hl hd h₈ hχ g (x.val f) v n hb]⟩

theorem launch_inj (v:Γ K→ℕ) (n:ℕ) (ha:0<a) (hb:7≤b) :
    Function.Injective (fun y:DotsCT.Block.First (placed I F) (hull ξ χ h₈)=>
      launch hm hl hd h₈ hχ y v n ha hb):=by
  intro y z e
  exact Subtype.ext (funext fun g=>tile_injective hm hl hd (congrFun (congrArg Subtype.val e) g))

theorem launch_two (v:Γ K→ℕ) (n:ℕ) (ha:0<a) (hb:7≤b) :
    (2:ℕ) • launch hm hl hd h₈ hχ x v n ha hb=0:=by
  apply Subtype.ext
  funext g i j
  exact tile_two hm hl hd _ _ _

theorem launch_u (v:Γ K→ℕ) (n:ℕ) (ha:0<a) (hb:7≤b) :
    U (launch hm hl hd h₈ hχ x v n ha hb)=0:=by
  apply Subtype.ext
  funext g i j
  rw [u_apply]
  change tile hm hl hd (x.val g) i (j+1)=0
  rw [tile,ite_eq_right (Nat.succ_ne_zero _)]
end DotsLift.CrossPrime.Triad.Horizontal

#print axioms DotsLift.CrossPrime.Triad.Horizontal.draw_move
#print axioms DotsLift.CrossPrime.Triad.Horizontal.tile_injective
#print axioms DotsLift.CrossPrime.Triad.Horizontal.tile_wave
#print axioms DotsLift.CrossPrime.Triad.Horizontal.launch_inj
#print axioms DotsLift.CrossPrime.Triad.Horizontal.launch_two
#print axioms DotsLift.CrossPrime.Triad.Horizontal.launch_u
