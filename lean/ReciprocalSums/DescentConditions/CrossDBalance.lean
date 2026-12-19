import ReciprocalSums.DescentCohomology.CTBalance
import ReciprocalSums.DescentConditions.CrossDLine
import ReciprocalSums.DescentConditions.CrossDActual

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ReciprocalSums.CrossDyad.Node
open ReciprocalSums.DescentCohomology ReciprocalSums.DescentCohomology.Bank ReciprocalSums.DescentCohomology.Bank.FiniteRow
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver Tube ReciprocalSums.Selmer ReciprocalSums.Frobenius
open scoped Classical
local notation "C" => ℂ_[2]
local notation "k" => ℚ_[2]
local notation "G" => Γ ℚ_[2]

section
variable {K:Type} [Field K] {m:ℚ} {n b e:ℕ} {t:Γ K→ℕ}

theorem frozen (sm:Stiff (m:k)) (F:K→+*k) {P:Geom (m:K)}
    (he:(2:ℕ)^e • P=0) (hf:∀σ:Γ k,act (m:K) (resGal F σ) P=P) :
    (4:ℕ) • P=0 := by
  have hh:∀σ:Γ k,act (m:k) σ (place m F P)=place m F P:=
    fun σ=>(place_act F σ P).symm.trans (congrArg _ (hf σ))
  obtain ⟨Q,hQ⟩:=(act_fixed _).mp hh
  let f:Points (m:k)→+Geom (m:k):=pointHom (ι k) rfl
  change f Q=place m F P at hQ
  have hf':Function.Injective f:=onPoints_injective (ι k) rfl
  have hq:(2:ℕ)^e • Q=0:=by
    apply hf'
    rw [map_nsmul,hQ,←map_nsmul,he,map_zero,map_zero]
  apply place_injective m F
  rw [map_nsmul,←hQ,←map_nsmul,sm.bound e Q hq,map_zero,map_zero]

theorem unbill (sm:Stiff (m:k)) (F:K→+*k)
    {x:Row (m:K)} (hx:x∈Walls (m:K) t (n+1) e)
    (hf:∀σ:Γ k,x (resGal F σ) n=0) :
    (4:ℕ) • x∈Walls (m:K) t n e := by
  obtain ⟨z,hz,he,rfl⟩:=hx
  have hk:(4:ℕ) • z n=0:= by
    apply frozen sm F (he n)
    intro σ
    exact sub_eq_zero.mp ((edge_head t hz (resGal F σ)).symm.trans (hf σ))
  let d:ℕ→Geom (m:K):=(4:ℕ) • z
  have hd (j:ℕ) (hj:n≤j) : d j=0:=by
    rcases hj.eq_or_lt with rfl|h
    · exact hk
    change (4:ℕ) • z j=0
    rw [hz _ h,smul_zero]
  refine ⟨d,hd,fun j=>?_,?_⟩
  · change (2:ℕ)^e • ((4:ℕ) • z j)=0
    rw [smul_comm,he,smul_zero]
  rw [edge_raise t hd (Nat.le_succ n)]
  exact map_nsmul _ _ _

theorem shrink_wall (sm:Stiff (m:k)) (F:K→+*k)
    {x:Row (m:K)} (hx:x∈Walls (m:K) t (n+b) e)
    (hf:∀σ:Γ k,∀j,n≤j→x (resGal F σ) j=0) :
    (4:ℕ)^b • x∈Walls (m:K) t n e := by
  induction b generalizing x with
  | zero => simpa using hx
  | succ b ih =>
    rw [pow_succ,mul_smul]
    have h:=unbill sm F (n:=n+b) hx (fun σ=>hf σ _ (by omega))
    apply ih h
    intro σ j hj
    change (4:ℕ) • x (resGal F σ) j=0
    rw [hf _ _ hj,smul_zero]


end
local notation "O" => ℤ_[2]
variable {K:Type} [Field K] {p n b e j r d N:ℕ} {m ε:ℚ}
variable {l:Points (m:k)→+k} {t:Γ k→ℕ}

theorem log_scale (s:Stiff (m:k)) (hl:Matches l)
    {Q W:Points (m:k)} (hj:(1/2:ℝ)^j≤‖l Q‖)
    {u v:Index r} (h:(2:ℕ)^d • (u.val • Q-v.val • Q)=(2:ℕ)^e • W)
    (hr:r+d+j+1≤e) : u=v:=by
  have hw:=(hl.norm s W).1
  have hz:=congrArg (fun P:Points (m:k)=>‖l P‖) h
  simp only [map_nsmul,map_sub,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,←sub_mul,
    norm_mul,norm_pow,FiveTermTwo.norm_two] at hz
  have hh:‖(u.val:k)-(v.val:k)‖≤(1/2:ℝ)^r:=by
    apply le_of_mul_le_mul_right _ (show 0<(1/2:ℝ)^(d+j) by positivity)
    calc
      _=(1/2:ℝ)^d * (‖(u.val:k)-(v.val:k)‖ * (1/2:ℝ)^j) := by rw [pow_add];ring
      _≤(1/2:ℝ)^d * (‖(u.val:k)-(v.val:k)‖ * ‖l Q‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj (norm_nonneg _)) (by positivity)
      _=(1/2:ℝ)^e * ‖l W‖:=hz
      _≤(1/2:ℝ)^(r+d+j+1)*2:=mul_le_mul
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr) hw (norm_nonneg _) (by positivity)
      _=(1/2:ℝ)^r * (1/2:ℝ)^(d+j):=by rw [pow_succ,pow_add,pow_add,pow_add];ring
  have he:PadicInt.toZModPow (p:=2) r ((u.val:O)-(v.val:O))=0:=by
    rw [FiniteRow.small_iff,PadicInt.coe_sub,PadicInt.coe_natCast,PadicInt.coe_natCast]
    exact hh
  rwa [map_sub,map_natCast,map_natCast,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,
    sub_eq_zero] at he

private theorem cmp_wall {A:Type} [AddCommGroup A] {a b c d:A} (h:b-d=a-c) : a-b=c-d:=by
  calc
    _ = (a-c-(b-d))+(c-d):=by abel
    _ = _ := by rw [h,sub_self,zero_add]

theorem top_scale (s:Stiff (m:k)) (hl:Matches l) {Q:Geom (m:k)} {P:Points (m:k)}
    (hP:(2:ℕ)^e • Q=base (m:k) P) (hj:(1/2:ℝ)^j≤‖l P‖)
    {x:Row (m:k)} {u v:Index r} (hx:x∈Walls (m:k) t (n+1) e)
    (hz:∀σ, x σ n=(2:ℕ)^d • (u.val • (act (m:k) σ Q-Q)-v.val • (act (m:k) σ Q-Q)))
    (hr:r+d+j+1≤e) : u=v:=by
  obtain ⟨z,hz₁,hz₂,rfl⟩:=hx
  let A:Geom (m:k):=(2:ℕ)^d • (u.val • Q-v.val • Q)-z n
  have hA (σ:Γ k):act (m:k) σ A=A:=by
    have hh:=hz σ
    rw [edge_head t hz₁,smul_sub u.val,smul_sub v.val,sub_sub_sub_comm,
      smul_sub] at hh
    change actHom (m:k) σ A=A
    unfold A
    rw [map_sub,map_nsmul,map_sub,map_nsmul,map_nsmul]
    exact cmp_wall hh
  obtain ⟨W,hW⟩:=(act_fixed _).mp hA
  apply log_scale s hl hj (W:=W) (d:=d) (e:=e) _ hr
  let f:Points (m:k)→+Geom (m:k):=pointHom (ι k) rfl
  have hf:Function.Injective f:=onPoints_injective (ι k) rfl
  apply hf
  change f W=A at hW
  change (2:ℕ)^e • Q=f P at hP
  simp only [map_nsmul,map_sub,hW,←hP]
  unfold A
  rw [smul_sub ((2:ℕ)^e),hz₂,sub_zero,smul_comm ((2:ℕ)^e) ((2:ℕ)^d),smul_sub ((2:ℕ)^e),
    smul_comm ((2:ℕ)^e) u.val,smul_comm ((2:ℕ)^e) v.val]

theorem first_diff (s:Stiff (m:k)) (hl:Matches l)
    {Q:Geom (m:k)} {P:Points (m:k)} (hP:(2:ℕ)^e • Q=base (m:k) P)
    (hj:(1/2:ℝ)^j≤‖l P‖)
    {y:Row (m:k)} (hy:move (m:k) (n+1) y=0)
    (hy':∀σ,y σ n=act (m:k) σ Q-Q)
    {u v:Fin (n+1)→Index r} (hN:n+1≤N)
    (h:(2:ℕ)^d • (blades (m:k) u y-blades (m:k) v y)∈Walls (m:k) t N e)
    (hr:r+(2*N+d)+j+1≤e) : u=v:=by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    let w:=blades (m:k) u y-blades (m:k) v y
    let a:=n-i.val
    let b:=N-(a+1)
    have hb:a+1+b=N:=by dsimp [a,b];omega
    have hc:(2:ℕ)^d • w∈Walls (m:k) t (a+1+b) e:=by rw [hb];exact h
    have hz:∀σ:Γ k,∀q,a+1≤q→((2:ℕ)^d • w) (resGal (RingHom.id k) σ) q=0:=by
      intro σ q hq
      let τ:=resGal (RingHom.id k) σ
      change (2:ℕ)^d • ((blades (m:k) u y-blades (m:k) v y) τ q)=0
      change n-i.val+1≤q at hq
      have he:y τ (q+i.val)=0:=by
        have hh:n+1≤q+i.val:=by omega
        have hf:=congrFun (congrFun hy τ) (q+i.val-(n+1))
        change y τ (q+i.val-(n+1)+(n+1))=0 at hf
        rwa [Nat.sub_add_cancel hh] at hf
      rw [lesser_blades hy ih τ q (by omega),he,smul_zero,smul_zero,sub_zero,smul_zero]
    have hwall:=shrink_wall s (RingHom.id k) hc hz
    refine top_scale s hl hP hj hwall (d:=2*b+d) ?_ (by omega)
    intro σ
    rw [pow_add,pow_mul,show (2:ℕ)^2=4 by decide,mul_smul]
    change (4:ℕ)^b • ((2:ℕ)^d • ((blades (m:k) u y-blades (m:k) v y) σ a))=_
    rw [lesser_blades hy ih σ a le_rfl,show a+i.val=n by dsimp [a];omega,hy']

theorem blades_separate (s:Stiff (m:k)) (hl:Matches l)
    {y:Row (m:k)} (hv:Valued m l t n b e j y)
    {u v:Fin (n+1)→Index r}
    (h:(2:ℕ)^d • (blades (m:k) u y-blades (m:k) v y)∈Walls (m:k) t (n+1+b) e)
    (hr:r+(2*(n+1+b)+d)+j+1≤e) : u=v:=by
  obtain ⟨Y,hY,hy,Q,P,hP,hj,hy'⟩:=hv
  refine first_diff (t:=t) s hl hP hj hy hy' (show n+1≤n+1+b by omega) ?_ hr
  have h₁:=(Walls _ _ _ _).sub_mem (blades_wall hY u) (blades_wall hY v)
  rw [map_sub,map_sub,sub_sub_sub_comm,smul_sub]
  exact (Walls _ _ _ _).sub_mem h ((Walls _ _ _ _).nsmul_mem h₁ _)


end ReciprocalSums.CrossDyad.Node

namespace ReciprocalSums.CrossPrime.Triad.Packet
open scoped Classical
open ReciprocalSums.CrossDyad
local notation "k" => ℚ_[2]
variable {α β:ℚ} (M:Packet α β)
include M

theorem stiff_ratio : Stiff ((β/α:ℚ):k) := by
  rw [Rat.cast_div]
  exact M.stiff

theorem sample_qlog :
    ∃ L:ReciprocalSums.EllipticCurves.Points ((β/α:ℚ):k) →+ k, Matches L ∧
      ∀ P, ‖L P‖≤2 ∧ (L P=0 → ∃ a:ℕ,Odd a ∧ (4:ℕ) • (a • P)=0) := by
  obtain ⟨L,hL⟩:=M.stiff_ratio.exists_log
  exact ⟨L,hL,hL.norm M.stiff_ratio⟩

end ReciprocalSums.CrossPrime.Triad.Packet
end
