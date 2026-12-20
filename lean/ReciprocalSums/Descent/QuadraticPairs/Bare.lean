import ReciprocalSums.Descent.QuadraticPairs.Fold

/-! Use the actual primitive line of the ordinary good coordinate.  Weighted
sums admit an integral base coefficient. Its size is controlled with no
dependence on the height of the unramified clock or the weights. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver Tube ReciprocalSums.Selmer
open CM Finset
open scoped Classical
local notation "C" => ℂ_[2]
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
local notation "A" => PadicAlgCl 2
variable {m ε:ℚ} {K n h e:ℕ} {ζ:A} {u:ZMod (2^n)→Tate.U n} {g:ZMod (2^n)→G}
    {Z:Points (m:C)→+C} {f:G} {x:L} {I:Type} [AddCommGroup I]
    {V:I→Geom (m:k)} {d:I}

def CloudLog (m:ℚ) (g:ZMod (2^n)→G) (ζ:A) (Z:Points (m:C)→+C)
    (f:G) (x:L) (h:ℕ) (d:I) (V:I→Geom (m:k)) (a:ZMod (2^n)→I→O) : Prop :=
  ∀i,evaluate2 (High.cloud g ζ (fun t=>weave f x (2^h) d (fun i=>(a t i:k)) i))=
    Z (local_view m (V i))

theorem true_log (s:High.Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (hZ:NormalLog (m:=m) Z) (H:HalfLine m ζ V) (hf:cyclo 2 f) (hfix:f ζ=ζ)
    (hd:(2:ℕ)^h•d=0) (hs:∀i,act (m:k) f (V i)=V (i+d)) (hx:Normal f (2^h) x) :
    ∃a:ZMod (2^n)→I→O,CloudLog m g ζ Z f x h d V a ∧
      bareLog m f x h d ζ g Z V (fun t i=>(a t i:k)):=by
  obtain ⟨hp,hf',ha,hv⟩:=H
  choose X hX using fun i=>log_algebraic hZ (hp i)
  have move (i:I) (σ:G) : evaluate2 (σ (X i))=Z (local_view m (act (m:k) σ (V i))):=
    log_action hZ (hp i) (hX i) σ
  have pair (i j:I) (σ:G) (he:act (m:k) σ (V i)=V j) : σ (X i)=X j:=
    evaluate2.injective (by rw [move,he,hX])
  have anti (i:I) (σ:G) (hc:σ∈inertia) (he:σ ζ= -ζ) : σ (X i)= -X i:=by
    apply evaluate2.injective
    rw [move,ha i σ hc he,map_neg,map_neg,map_neg,hX]
  obtain ⟨b,hb,hrel⟩:=s.rows hζ X
    (fun i σ hc he=>pair i i σ (hf' i σ hc he)) anti
    (fun i σ hc he=>pair i i σ (hv i σ hc he))
  choose a ha using fun t=> (represent hf h hx hd (fun i=>b i t)
    (fun i=>hrel f hfix i _ (pair i _ f (hs i)) t)).exists
  have bound (t:ZMod (2^n)):∀i,‖a t i‖≤1:=by
    apply (weave_norm h hx d (a t) (show (0:ℝ)≤1 by norm_num)).mp
    intro i
    rw [←ha]
    refine ((hb i).2 t).trans ?_
    rw [hX]
    have he := (small_isometry hZ (hp i)).1.le.trans (hp i).2
    linarith
  have he (i:I):(fun t=>weave f x (2^h) d (a t) i)=b i:=
    funext fun t=>(congrFun (ha t) i).symm
  refine ⟨fun t i=>⟨a t i,bound t i⟩,?_,?_⟩
  · intro i
    change evaluate2 (High.cloud g ζ (fun t=>weave f x (2^h) d (a t) i))=_
    rw [he]
    exact (congrArg evaluate2 (hb i).1.symm).trans (hX i)
  intro _ i θ
  change literal m g Z (V i) θ = Tate.kernel θ (High.branch hζ) 1 *
      High.weighted (fun t=>weave f x (2^h) d (a t) i) θ
  rw [he]
  simpa only [literal,High.reading,move] using s.read hζ (hb i) θ

variable [Fintype I]
def blend (d:I) (w:I→ℕ) (a:ZMod (2^n)→I→O) (t:ZMod (2^n)) (j:ℕ) : k :=
    ∑i,(w i:k)*(a t (i-j•d):k)

lemma weave_blend (f:G) (x:L) (h:ℕ) (d:I) (w:I→ℕ)
    (a:ZMod (2^n)→I→O) (t:ZMod (2^n)) :
    (∑i,(w i:C)*toC (weave f x (2^h) d (fun i=>(a t i:k)) i))=
      toC (cluster f x (2^h) (blend d w a t)):=by
  simp only [blend,weave,cluster,map_sum,map_mul,map_natCast,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun i _=>?_
  ring

theorem view_cloud (g:ZMod (2^n)→G) (ζ:A) (b:ZMod (2^n)→L) :
    evaluate2 (High.cloud g ζ b)=∑t,toC (b t)*evaluate2 (g t (ζ+ζ⁻¹)):=by
  rw [High.cloud,map_sum]
  exact Finset.sum_congr rfl fun t _=>map_mul evaluate2 _ _

theorem CloudLog.blended {a:ZMod (2^n)→I→O} (hc:CloudLog m g ζ Z f x h d V a)
    (w:I→ℕ) :
    (∑i,(w i:C)*Z (local_view m (V i))) =
      evaluate2 (High.cloud g ζ (fun t=>cluster f x (2^h) (blend d w a t))):=by
  unfold CloudLog at hc
  simp only [←hc,view_cloud,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _=>?_
  rw [←weave_blend f x h d w a t,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _=>(mul_assoc _ _ _).symm

def principal (a:ZMod (2^n)→I→O) (i:I) : O :=
  a 0 i-a (Dyadic.digit n (Tate.flip n)) i

lemma initial (a:ZMod (2^n)→I→O) (w:I→ℕ) (d:I) :
    blend d w a 0 0-blend d w a (Dyadic.digit n (Tate.flip n)) 0=
      (↑(∑i,(w i:O)*principal a i):k):=by
  simp only [blend,principal,zero_smul,sub_zero,PadicInt.coe_sum,PadicInt.coe_mul,
    PadicInt.coe_natCast,PadicInt.coe_sub,mul_sub,Finset.sum_sub_distrib]

theorem CloudLog.project (s:High.Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (hx:Normal f (2^h) x) {a:ZMod (2^n)→I→O} (hc:CloudLog m g ζ Z f x h d V a)
    (w:I→ℕ) :
    (1/2:ℝ)^(n+2)*‖(↑(∑i,(w i:O)*principal a i):k)‖≤
      ‖∑i,(w i:C)*Z (local_view m (V i))‖:=by
  rw [hc.blended]
  apply le_trans _ (s.extract hζ (fun t=>cluster f x (2^h) (blend d w a t)))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let c:ℕ→k:=blend d w a 0-blend d w a (Dyadic.digit n (Tate.flip n))
  have hh : cluster f x (2^h) c=cluster f x (2^h) (blend d w a 0)-
      cluster f x (2^h) (blend d w a (Dyadic.digit n (Tate.flip n))):=by
    simp only [c,cluster,Pi.sub_apply,map_sub,mul_sub,Finset.sum_sub_distrib]
  rw [←hh,←initial a w d]
  exact (cluster_iff h hx c (norm_nonneg _)).mp le_rfl 0 (by positivity)

theorem CloudLog.bound (s:High.Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (hx:Normal f (2^h) x) {a:ZMod (2^n)→I→O} (hc:CloudLog m g ζ Z f x h d V a)
    (sample:Sample K ε m) (hZ:NormalLog (m:=m) Z)
    {D:I→Geom (m:k)} (w:I→ℕ) {r:I→I} (hd:∀i,D (r i)= -D i)
    (hV:∀i,(2:ℕ)^e • D i=V i)
    {P:Geom (m:k)} (hp:(2:ℕ)^e • P=0)
    (hf:∀σ∈inertia,σ ζ=ζ→
      (∑i,w i • (act (m:k) σ (D i)-D i))=act (m:k) σ P-P)
    (ha:∀σ∈inertia,σ ζ= -ζ→
      (∑i,w i • (act (m:k) σ (D (r i))-D i))=act (m:k) σ (-P)-P) :
    (2:O)^e ∣ (2:O)^(2*(n+2)) * (∑i,(w i:O)*principal a i):=by
  have h := osc_bound sample hZ hζ w hd hp hf ha
  simp only [hV] at h
  have hh:=mul_le_mul_of_nonneg_left (hc.project s hζ hx w)
    (show 0≤(1/2:ℝ)^(n+2) by positivity)
  rw [←mul_assoc,←pow_add,←two_mul] at hh
  have hn : ‖(2:O)‖=(1/2:ℝ) := by simpa using PadicInt.norm_p (p:=2)
  have hq:= (hh.trans h).trans (mul_le_of_le_one_right (by positivity) (by norm_num))
  apply Ideal.mem_span_singleton.mp
  rw [show (2:O)=((2:ℕ):O) from rfl,←PadicInt.norm_le_pow_iff_mem_span_pow,
    Nat.cast_ofNat,Nat.cast_ofNat,norm_mul,norm_pow,hn,zpow_neg,zpow_natCast,
    ←inv_pow,←one_div]
  exact hq

end ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
end
