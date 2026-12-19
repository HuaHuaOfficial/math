import ReciprocalSums.ModularForms.CrossHMeter

/-! Equality with the actual tame count, before and after displacement. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.EllipticCurves.Center (cutGroup)
open ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.Tate CM.Dyadic
open CM.AxisPair.Ray (Law)
open CM.Return.Landing (Model newZ)
open ReciprocalSums.Selmer (Quad Cuts)
open ReciprocalSums.Frobenius (AA AbsoluteFrob)
open NumberField
open scoped Classical TensorProduct nonZeroDivisors

open CM.AxisPair CM.Return CM.QSeries.Jet Filter
open CM.AxisPair.Ray (Siblings Down Positioned positioned reindexed reindexed_order reindexed_eval afterSplit afterSplit_eval)
open ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.OnePlace IsLocalRing
namespace Ray
local notation "K₂" => ℂ_[2]
variable {χ:Quad ℚ} {p N n q r k j:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime]
    {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {a:ClassGroup (𝓞 W)→ℤ_[2]} {α β δ:ℚ} {M:Model}
    {D₀:ComplexFrame α β} {c:ℂ} {ιc:AA→+*ℂ}
    {ψ : cutGroup χ →* ReciprocalSums.OnePlace.Dyadic} {u:ℤ_[2]ˣ}
    {v : ℕ → cutGroup χ} {l : ℕ → ℕ}
    {σ:ℂ→+*K₂}
def Sound (n j:ℕ) (u:ℤ_[2]ˣ) (a:ClassGroup (𝓞 W)→ℤ_[2]) (G:Geom α β→+K₂)
    (Y:CM.Disk (𝓞 W) (n+1)→Geom α β) (B:PowerSeries ℤ_[2]) : Prop :=
  edgeOrder B=j ∧ ∀ {θ η:AddChar (ZMod (2^(n+1))) K₂} {π:RootRing ℤ_[2] n→+*K₂}
    {ζ:AddChar (R (n+1)) K₂},θ.IsPrimitive → η.IsPrimitive → ζ.IsPrimitive →
    Down 0 (n+1) u η θ → Positioned π θ →
    π (specialize (two_mem two_adic_irreducible) n B)=paired η ζ a G Y

def Metered (χ:Quad ℚ) (α β δ:ℚ) (ψ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic)
    (l:ℕ→ℕ) (v:ℕ→cutGroup χ) (j:ℕ)
    (X:WithEis W p N q) (M:Model) (ιc:AA→+*ℂ)
    (D₀:ComplexFrame α β) (c:ℂ) : Prop :=
  ∃ σ:ℂ→+*K₂, (∀ x, σ (X.o.i x)=incl (X.S.e x)) ∧
  ∃ G:Geom α β→+K₂, Calibrated (σ.comp ιc) δ G ∧
    ∃ a:ClassGroup (𝓞 W)→ℤ_[2], Labels (e:=X.S.e) (o:=X.o) X.R a ∧
    ∃ u:ℤ_[2]ˣ,
      (∀g, Law ιc X.o X.S.e X.πN X.R a g ((2:ℤ_[2])^0*(u.val*(ψ g).toAdd))) ∧
      ∀ᶠ n:ℕ in atTop, j+16<2^n ∧ ∃ D:Fibre X.S.e X.o (n+1),
        let Y := Triad.read ιc M α β ∘ D.genuine X.πN X.R
        SignedDisk X M ιc σ δ G a D ∧
        (∀x,AbelianAt χ (Y x)) ∧ Pack (n+1) 0 u ψ a X ιc M D₀ c D ∧
        ∃ B:PowerSeries ℤ_[2], Sound n j u a G Y B ∧
        (∀ θ:AddChar (ZMod (2^(n+1))) K₂, θ.IsPrimitive →
          ∃ η:AddChar (ZMod (2^(n+1))) K₂, η.IsPrimitive ∧ Down 0 (n+1) u η θ ∧
            sum η (coord a) Y≠0 ∧ sum η⁻¹ (coord a) Y≠0) ∧
        ∀ᶠ i in atTop, ∃ (_:Fact (l i).Prime) (_:AbsoluteFrob (l i) (v i).val)
          (P:Split (𝓞 W) (l i))
          (H:Siblings D X.R a P ((2:ℤ_[2])^0*(u.val*(ψ (v i)).toAdd))),
          let Z := trace H Y
          Compare (n+1) 0 u ψ (l i) (v i) a Y Z ∧
            Sound n (j+16) u a G Z (afterSplit n (Series.pointTrace (E α β) (l i)) (ψ (v i)) B)

private theorem angle_root (n:ℕ) :
    ∃ θ:AddChar (ZMod (2^n)) K₂, θ.IsPrimitive := by
  obtain ⟨_,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K₂ (2^n)
  exact ⟨_,AddChar.zmodChar_primitive_of_primitive_root _ hζ⟩

theorem Moored.metered (hα:α≠0) (hβ:β≠0) (hab:α≠β)
    (ho:p%8=7) (hu:∀x:𝓞 W,IsUnit x→x=1∨x= -1)
    (hχ:Cuts (-(p:ℚ)) χ) (hs:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ))))
    {b:ℕ→ℤ_[2]} (hb:X.Marked b)
    (hl:Tendsto l atTop atTop)
    (hv:∀ᶠ i in atTop, (l i).Prime ∧ AbsoluteFrob (l i) (v i).val ∧
      shave 3 (ψ (v i))=Multiplicative.ofAdd 4)
    (h:Moored χ α β δ ψ l v X M ιc D₀ c) :
    Metered χ α β δ ψ l v (2*charge (fun r=> -b r) (tame N).toList) X M ιc D₀ c := by
  obtain ⟨σ,hσ,G,hG,a,ha,u,law,k₀,hall⟩ := h
  let l₀ := Series.cover α β + 2
  refine ⟨σ,hσ,G,hG,a,ha,u,law,?_⟩
  let j := 2*charge (fun r=> -b r) (tame N).toList
  filter_upwards [eventually_ge_atTop k₀,eventually_ge_atTop (j+16)] with n hn hn'
  have ht : j+16<2^n := lt_of_le_of_lt hn' (Nat.lt_two_pow_self)
  obtain ⟨D,hdisk,hA,hP,hT⟩ := hall n hn
  let Y := Triad.read ιc M α β ∘ D.genuine X.πN X.R
  have hk : j<2^n := by omega
  have hold := hdisk.old ho hu hχ hs
    (v':=fun g=>(2:ℤ_[2])^0*(u.val*(ψ g).toAdd)) law hσ hG hb hk
  obtain ⟨B,hB⟩ := hold.meter (two_mem two_adic_irreducible) hk u
  obtain ⟨θ₀,hθ₀⟩ := angle_root (n+1)
  obtain ⟨ζ₀,hζ₀⟩ := angle_root (n+1+2)
  obtain ⟨η₀,hη₀,hd₀,_⟩ := hT θ₀ hθ₀
  obtain ⟨π₀,hπ₀⟩ := positioned hθ₀
  obtain ⟨hoB,heB⟩ := hB hθ₀ hη₀ hζ₀ hd₀ hπ₀
  refine ⟨ht,D,hdisk,hA,hP,B,⟨hoB,?_⟩,?_,?_⟩
  · intro θ η π ζ hθ hη hζ hd hπ
    exact (hB hθ hη hζ hd hπ).2
  · intro θ hθ
    obtain ⟨η,hη,hd,h₁,h₂,_⟩ := hT θ hθ
    exact ⟨η,hη,hd,h₁,h₂⟩
  obtain ⟨C,_,_,hpack⟩ := hP
  filter_upwards [hv,hl.eventually (eventually_gt_atTop (C+l₀))] with i hi hii
  let _ : Fact (l i).Prime := ⟨hi.1⟩
  obtain ⟨P,H,_,hc⟩ := hpack (l i) (by omega) (v i) hi.2.1
  have he := even_point hα hβ hab (r:=l i) (by dsimp [l₀] at hii; omega) (by dsimp [l₀] at hii; omega)
  have hbit := hc.meter (two_mem two_adic_irreducible) hπ₀ ht he hi.2.2 hη₀ hζ₀ hd₀ hoB heB
  refine ⟨inferInstance,hi.2.1,P,H,hc,hbit.1,?_⟩
  intro θ η π ζ hθ hη hζ hd hπ
  exact (hc.meter (two_mem two_adic_irreducible) hπ ht he hi.2.2 hη hζ hd hoB
    (hB hθ hη hζ hd hπ).2).2.1

end Ray
end ReciprocalSums.CrossPrime.Triad
