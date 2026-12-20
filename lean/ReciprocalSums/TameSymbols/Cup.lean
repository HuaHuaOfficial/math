import ReciprocalSums.Diophantine.SplitNorm
import ReciprocalSums.Arithmetic.Steinberg
import ReciprocalSums.Arithmetic.Restriction

/-!
# A nonzero local symbol obstructs a continuous cup splitting

The splitting is the existence of an actual locally constant one-cochain
on the absolute Galois group. Extracting a norm equation first over
the ground field avoids a choice of decomposition subgroup.
-/
noncomputable section
namespace ReciprocalSums.TameSymbols
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Tower Filter
open scoped Classical Topology
variable {K : Type} [Field K] [CharZero K]

def bits (χ : Quad K) (σ : Γ K) : ZMod 2 := if χ σ=1 then 0 else 1

omit [CharZero K] in
theorem bits_sign (χ : Quad K) (σ : Γ K) : sgnB K (bits χ σ)=sign (Ω K) (χ σ) := by
  rcases Int.units_eq_one_or (χ σ) with he|he <;> simp [bits,he,sgnB]

theorem bits_char (χ : Quad K) : CharOn ⊤ (bits χ) := by
  constructor
  · intro σ
    have h : ∀ᶠ τ in 𝓝 σ, χ τ=χ σ :=
      χ.continuous.continuousAt.eventually
        ((isOpen_discrete ({χ σ} : Set ℤˣ)).eventually_mem (Set.mem_singleton _))
    filter_upwards [h] with τ he
    simp [bits,he]
  intro σ _ τ _
  apply sgnB_inj (k:=K)
  rw [sgnB_add,bits_sign,bits_sign,bits_sign,map_mul,sign_mul]

def CupZero (χ ψ : Quad K) : Prop :=
  SplitOn ⊤ (fun σ τ => bits χ σ * bits ψ τ)

theorem cup_norm {a b : K} {χ ψ : Quad K} (ha : Cuts a χ) (hb : Cuts b ψ)
    (h : CupZero χ ψ) : ∃ u v : K, u^2-a*v^2=b := by
  obtain ⟨x,hx,hx',hx''⟩ := ha
  obtain ⟨y,hy,hy',hy''⟩ := hb
  have ex : Eigen ⊤ (bits χ) x := ⟨hx,fun σ _ => by rw [bits_sign,hx'']⟩
  have ey : Eigen ⊤ (bits ψ) y := ⟨hy,fun σ _ => by rw [bits_sign,hy'']⟩
  obtain ⟨U,V,hU,hV,he⟩ := norm_of_split (H:=⊤) (by simp)
    (bits_char χ) (bits_char ψ) ex ey h
  obtain ⟨u,hu⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=K) U).mpr
    (fun σ => hU σ (Subgroup.mem_top _))
  obtain ⟨v,hv⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=K) V).mpr
    (fun σ => hV σ (Subgroup.mem_top _))
  refine ⟨u,v,(ι K).injective ?_⟩
  rw [map_sub,map_mul,map_pow,map_pow,show ι K u=U from hu,show ι K v=V from hv,
    ←hx',←hy',he]

theorem cup_obstruction {a b : K} {χ ψ : Quad K} (ha : Cuts a χ) (hb : Cuts b ψ)
    {r : ℕ} [Fact r.Prime] (f : K →+* ℚ_[r])
    (he : ReciprocalSums.HilbertSymbols.H (f a) (f b)=1) : ¬CupZero χ ψ := by
  intro hc
  obtain ⟨u,v,h⟩ := cup_norm ha hb hc
  have hs := congrArg f h
  rw [map_sub,map_mul,map_pow,map_pow] at hs
  have ha' := (map_ne_zero_iff _ f.injective).mpr ha.ne
  have hb' := (map_ne_zero_iff _ f.injective).mpr hb.ne
  rw [←hs,ReciprocalSums.HilbertSymbols.norm_zero ha' (hs.trans_ne hb')] at he
  exact zero_ne_one he

end ReciprocalSums.TameSymbols
