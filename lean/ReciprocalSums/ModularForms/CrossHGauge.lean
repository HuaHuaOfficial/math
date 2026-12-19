import ReciprocalSums.ModularForms.CrossHPaired
import ReciprocalSums.ModularForms.CrossHCalibrate
import ReciprocalSums.LevelStructures.CrossKParity
import ReciprocalSums.LevelStructures.CrossKSupport
import ReciprocalSums.DescentCohomology.CTChosen
import ReciprocalSums.DescentCohomology.CTSeed

/-! Select the common reader first.  Its two finite tensor traces use
the same disk and the same auxiliary Frobenius. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2250000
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

open CM.AxisPair CM.Return Filter UpperHalfPlane
open CM.AxisPair.Ray (Siblings Down)
open ReciprocalSums.OnePlace ReciprocalSums.EllipticCurves.Horizontal IsLocalRing
namespace Ray
variable {χ:Quad ℚ} {p N n q d r k j:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime]
    {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {a:ClassGroup (𝓞 W)→ℤ_[2]} {α β:ℚ}

theorem even_point (hα:α≠0) (hβ:β≠0) (hab:α≠β)
    [hr:Fact r.Prime] (hc:Series.cover α β<r) (h₂:2<r) :
    (2:ℤ) ∣ Series.pointTrace (E α β) r := by
  have hw : ¬r∣Series.cover α β :=
    fun h => hc.not_ge (Nat.le_of_dvd (Series.cover_pos hα hβ hab) h)
  have ho := hr.out.odd_of_ne_two h₂.ne'
  have hh := Series.trace_even hα hβ hab h₂.ne' ho
    (by rw [(Series.away hα hβ hab hw).2];change (r:ℤ)≠0;exact_mod_cast hr.out.ne_zero)
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hh

local notation "K₂" => ℂ_[2]

variable {ψ : cutGroup χ →* ReciprocalSums.OnePlace.Dyadic} {u:ℤ_[2]ˣ}
    {v : ℕ → cutGroup χ} {l : ℕ → ℕ}

theorem Compare.paired_bit [Fact r.Prime] {g:cutGroup χ}
    {Y Z:CM.Disk (𝓞 W) (n+1+d)→Geom α β}
    (hc:Compare (n+1) d u ψ r g a Y Z)
    {η:AddChar (ZMod (2^(n+1+d))) K₂} {ζ:AddChar (R (n+1+d)) K₂}
    {θ:AddChar (ZMod (2^(n+1))) K₂}
    (ht : j+16<2^n) (he : (2:ℤ) ∣ Series.pointTrace (E α β) r)
    (h4 : shave 3 (ψ g)=Multiplicative.ofAdd 4)
    (hη:η.IsPrimitive) (hζ:ζ.IsPrimitive) (hd:Down d (n+1) u η θ)
    (G:Geom α β→+K₂) (t:K₂)
    {O:Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (h₂ : (2:O)∈maximalIdeal O)
    {π:RootRing O n→+*K₂} (hπ : Function.Injective π) (hθ : θ 1=π (character O n))
    {B B' U:PowerSeries O} (hb : edgeOrder B=j) (hu : IsUnit U)
    (hY : π (specialize h₂ n B)=t * Triad.Ray.paired η ζ a G Y)
    (hZ : π (specialize h₂ n B')=π (specialize h₂ n U) * t * Triad.Ray.paired η ζ a G Z) :
    edgeOrder B'=↑(j+16:ℕ) := by
  have hn : 3≤n+1 := by
    by_contra! hh
    have he' : 2^n ≤ (2:ℕ)^2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  refine ReciprocalSums.DescentCohomology.Seed.detect (a:=(Series.pointTrace (E α β) r:O)) h₂ hπ hθ hn ht h4 ?_ hu hb ?_
  · obtain ⟨x,hx⟩ := he
    rw [hx,Int.cast_mul,Int.cast_ofNat,map_mul,(residue_eq_zero_iff _).mpr h₂,zero_mul]
  have hx : π (specialize h₂ n (PowerSeries.C (Series.pointTrace (E α β) r:O)))=(Series.pointTrace (E α β) r:K₂) := by
    rw [map_intCast,map_intCast,map_intCast]
  rw [hZ,hY,hx,hc.paired (by omega) hη hζ hd G]
  unfold CM.AxisPair.Ray.factor
  ring

def Gauged (χ:Quad ℚ) (α β:ℚ) (p:ℕ) [Fact p.Prime] (ψ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic)
    (l:ℕ→ℕ) (v:ℕ→cutGroup χ) : Prop :=
  ∀ (ρ:AA→+*K₂) (δ:ℚ), δ≠0 → ‖(δ:K₂)‖≤1 →
  ∃ G:Geom α β→+K₂, Calibrated ρ δ G ∧
  ∀ (N q:ℕ) [NeZero N] [Fact q.Prime] (W:Type) [Field W] [NumberField W]
    [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    (X:WithEis W p N q) (M:Model) (ιc:AA→+*ℂ) (hN:1<N)
    (D₀:ComplexFrame α β) (c:ℂ),
    (∀x:𝓞 W,IsUnit x→x=1∨x= -1) →
    D₀.Param M hN 0 c → (∀ᶠ z:ℍ in atImInfty,Landing.chart M N z 2≠0) →
    Realized χ α β M X ιc →
    ∃ a:ClassGroup (𝓞 W)→ℤ_[2], Labels (e:=X.S.e) (o:=X.o) X.R a ∧
    ∃ d:ℕ, ∃ u:ℤ_[2]ˣ,
      (∀g, Law ιc X.o X.S.e X.πN X.R a g ((2:ℤ_[2])^d*(u.val*(ψ g).toAdd))) ∧
      ∃ k₀:ℕ, ∀ n:ℕ, k₀≤n → ∃ D:Fibre X.S.e X.o (n+1+d),
        let Y := Triad.read ιc M α β ∘ D.genuine X.πN X.R
        (∀x,AbelianAt χ (Y x)) ∧ Pack (n+1) d u ψ a X ιc M D₀ c D ∧
        ∀ (θ:AddChar (ZMod (2^(n+1))) K₂), θ.IsPrimitive →
        ∃ η:AddChar (ZMod (2^(n+1+d))) K₂, η.IsPrimitive ∧ Down d (n+1) u η θ ∧
          sum η (coord a) Y≠0 ∧ sum η⁻¹ (coord a) Y≠0 ∧
          ∀ (O:Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
            [IsAdicComplete (maximalIdeal O) O] (hi:Irreducible (2:O))
            (κ:O→+*K₂), Function.Injective κ →
          ∃ π:RootRing O n→+*K₂, Function.Injective π ∧
            (∀x:O, π (AdjoinRoot.of (shift O n) x)=κ x) ∧ π (character O n)=θ 1 ∧
          ∀ᶠ i in atTop, ∃ (_:Fact (l i).Prime) (_:AbsoluteFrob (l i) (v i).val)
            (P:Split (𝓞 W) (l i))
            (H:Siblings D X.R a P ((2:ℤ_[2])^d*(u.val*(ψ (v i)).toAdd))),
            let Z := trace H Y
            Compare (n+1) d u ψ (l i) (v i) a Y Z ∧
            ∀ (ζ:AddChar (R (n+1+d)) K₂) (t:K₂) (B B' U:PowerSeries O) (j:ℕ),
              ζ.IsPrimitive → j+16<2^n → edgeOrder B=j → IsUnit U →
              π (specialize (two_mem hi) n B)=t * paired η ζ a G Y →
              π (specialize (two_mem hi) n B')=
                π (specialize (two_mem hi) n U) * t * paired η ζ a G Z →
              edgeOrder B'=↑(j+16:ℕ)

theorem gauge (hα:α≠0) (hβ:β≠0) (hab:α≠β)
    (ha₀:‖(α:ℚ_[2])‖≤1) (hm:‖1-((β/α:ℚ):ℚ_[2])‖≤1/4)
    (hr:Reversed ψ) (hs:Function.Surjective ψ)
    (hχ:Cuts (-(p:ℚ)) χ) (ho:p%8=7) (hl:Tendsto l atTop atTop)
    (hv:∀ᶠ i in atTop, (l i).Prime ∧ AbsoluteFrob (l i) (v i).val ∧
      shave 3 (ψ (v i))=Multiplicative.ofAdd 4) :
    Gauged χ α β p ψ l v := by
  intro ρ δ hδ hδ'
  obtain ⟨G,hG⟩ := calibrated hα ha₀ hm ρ hδ hδ'
  refine ⟨G,hG,?_⟩
  intro N q hN hq W _ _ _ X M ιc hN₁ V c hu hp hsafe h
  obtain ⟨a,ha,d,u,law,k₀,hw⟩ := finite_system ψ hr hs hα hβ hab hχ ho hu hp hsafe h
  refine ⟨a,ha,d,u,law,k₀,?_⟩
  intro n hn
  obtain ⟨D,hA,hP,hT⟩ := hw (n+1) (by omega)
  obtain ⟨C,W',hW',hZ'⟩ := hP
  refine ⟨D,hA,⟨C,W',hW',hZ'⟩,?_⟩
  intro θ hθ
  obtain ⟨η,hη,hd,hf,hb,_⟩ := hT K₂ θ hθ
  refine ⟨η,hη,hd,hf,hb,?_⟩
  intro O _ _ _ _ hi κ hκ
  obtain ⟨σ,hσ,hc,he⟩ := chosen_embedding hi hκ hθ
  refine ⟨σ,hσ,hc,he,?_⟩
  filter_upwards [hv,hl.eventually (eventually_gt_atTop C),
    hl.eventually (eventually_gt_atTop (Series.cover α β)),
    hl.eventually (eventually_gt_atTop 2)] with i hi' hC hcov htwo
  letI : Fact (l i).Prime := ⟨hi'.1⟩
  obtain ⟨P,H,_,Hc⟩ := hZ' (l i) hC (v i) hi'.2.1
  refine ⟨inferInstance,hi'.2.1,P,H,Hc,?_⟩
  intro ζ t B B' U j hζ ht' hb' hu' hY hZ
  exact Hc.paired_bit ht' (even_point hα hβ hab hcov htwo) hi'.2.2
    hη hζ hd G t (two_mem hi) hσ he.symm hb' hu' hY hZ

end Ray
end ReciprocalSums.CrossPrime.Triad
