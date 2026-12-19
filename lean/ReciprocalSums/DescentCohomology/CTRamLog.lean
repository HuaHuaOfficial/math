import ReciprocalSums.DescentCohomology.CTRowLog
import ReciprocalSums.LocalRamification.RamPlus

/-!
# Fixed ramified layer, all tame levels, one integral logarithm table

Apply the algebraic small logarithm to points in the actual completion.
The coefficients after extracting the ramified Gauss factor are unramified.
They carry the same address translation under a Frobenius fixed on ζ.
A single unramified normal basis now gives an ordinary integral row before
specialization at any of the finite characters.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver Tube ReciprocalSums.Selmer
open CM
open scoped Classical
local notation "C" => ℂ_[2]
local notation "A" => PadicAlgCl 2
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
variable {m:ℚ} {n h:ℕ} {Z:Points (m:C)→+C}
    {ζ:A} {u:ZMod (2^n)→Tate.U n} {g:ZMod (2^n)→G}
    {B:Type} [AddCommGroup B] {V:B→Geom (m:k)}
    {d:B} {f:G} {x:L}

def HalfLine (m:ℚ) (ζ:A) (V:B→Geom (m:k)) : Prop :=
  (∀i,thin m (V i)) ∧
  (∀i,∀γ∈inertia,γ ζ=ζ→act (m:k) γ (V i)=V i) ∧
  (∀i,∀γ∈inertia,γ ζ= -ζ→act (m:k) γ (V i)= -V i) ∧
  ∀i,∀γ∈inertia,γ ζ=ζ⁻¹→act (m:k) γ (V i)=V i

def literal (m:ℚ) (g:ZMod (2^n)→G) (Z:Points (m:C)→+C) (P:Geom (m:k))
    (θ:AddChar (ZMod (2^n)) C) : C :=
  ∑ t,θ (-t)*Z (local_view m (act (m:k) (g t) P))

omit [AddCommGroup B] in
theorem half_rows (s:High.Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (hZ:NormalLog (m:=m) Z) (H:HalfLine m ζ V) :
    ∃b:B→ZMod (2^n)→L, (∀i t,‖toC (b i t)‖≤1) ∧
      (∀f:G,f ζ=ζ→∀i j,act (m:k) f (V i)=V j→∀t,run f (b i t)=b j t) ∧
      ∀i,∀θ:AddChar (ZMod (2^n)) C,
        literal m g Z (V i) θ =
          Tate.kernel θ (High.branch hζ) 1 * High.weighted (b i) θ := by
  obtain ⟨hp,hx,ha,hs⟩:=H
  choose X hX using fun i=>log_algebraic hZ (hp i)
  have move (i:B) (f:G) : evaluate2 (f (X i))=Z (local_view m (act (m:k) f (V i))) :=
    log_action hZ (hp i) (hX i) f
  have pair (i j:B) (f:G) (he:act (m:k) f (V i)=V j) : f (X i)=X j :=
    evaluate2.injective (by rw [move,he,hX])
  have anti (i:B) (γ:G) (hc:γ∈inertia) (he:γ ζ= -ζ) : γ (X i)= -X i := by
    apply evaluate2.injective
    rw [move,ha i γ hc he,map_neg,map_neg,map_neg,hX]
  obtain ⟨b,hb,hrel⟩:=s.rows hζ X
    (fun i γ hc he=>pair i i γ (hx i γ hc he)) anti
    (fun i γ hc he=>pair i i γ (hs i γ hc he))
  refine ⟨b,?_,fun f hf i j he=>hrel f hf i j (pair i j f he),?_⟩
  · intro i t
    refine ((hb i).2 t).trans ?_
    rw [hX]
    have he := (small_isometry hZ (hp i)).1.le.trans (hp i).2
    linarith
  intro i θ
  simpa only [literal,High.reading,move] using s.read hζ (hb i) θ

def bareLog (m:ℚ) (f:G) (x:L) (h:ℕ) (d:B) (ζ:A)
    (g:ZMod (2^n)→G) (Z:Points (m:C)→+C) (V:B→Geom (m:k))
    (c:ZMod (2^n)→B→k) : Prop :=
  ∀(hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ)), ∀i,∀θ:AddChar (ZMod (2^n)) C,
    literal m g Z (V i) θ = Tate.kernel θ (High.branch hζ) 1 *
      High.weighted (fun t=>weave f x (2^h) d (c t) i) θ

theorem ramified_weave (s:High.Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (hZ:NormalLog (m:=m) Z) (H:HalfLine m ζ V) (hf:cyclo 2 f) (hfix:f ζ=ζ)
    (hd:(2:ℕ)^h•d=0) (hs:∀i,act (m:k) f (V i)=V (i+d)) (hx:Normal f (2^h) x) :
    ∃c:ZMod (2^n)→B→O, bareLog m f x h d ζ g Z V (fun t i=>(c t i:k)) := by
  obtain ⟨b,hb,hr,hread⟩:=half_rows s hζ hZ H
  choose a ha using fun t=> (represent hf h hx hd (fun i=>b i t)
    (fun i=>hr f hfix i _ (hs i) t)).exists
  have bound (t:ZMod (2^n)) : ∀i,‖a t i‖≤1 := by
    apply (weave_norm h hx d (a t) (show (0:ℝ)≤1 by norm_num)).mp
    intro i
    rw [←ha]
    exact hb i t
  refine ⟨fun t i=>⟨a t i,bound t i⟩,?_⟩
  intro hζ' i θ
  change literal m g Z (V i) θ = Tate.kernel θ (High.branch hζ') 1 *
      High.weighted (fun t=>weave f x (2^h) d (a t) i) θ
  have he:(fun t=>weave f x (2^h) d (a t) i)=b i := by
    funext t
    exact (congrFun (ha t) i).symm
  rw [he]
  exact hread i θ

end ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
end
