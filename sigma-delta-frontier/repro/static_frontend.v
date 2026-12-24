// Static-seed first-order quantizer for a known fixed-point digital payload.
// Models an ideal carry decision, NOT a replacement for an analog input DAC.
// X and V are UQ0.W; D is two's-complement scaled by 2^W.
// Signed corrected_sample is scaled by 2^W (supplies one-bit output separately).
module static_step #(parameter W=8)(
 input [W-1:0] x,v,
 input signed [W:0] d,
 output valid, bit_out,
 output [W-1:0] v_next,
 output signed [W+1:0] corrected_sample
);
 localparam signed [W+1:0] ONE = {2'b01,{W{1'b0}}};
 wire signed [W+1:0] xw=$signed({2'b00,x});
 wire signed [W+1:0] dw=$signed({d[W],d});
 wire signed [W+1:0] xp=xw+dw;
 assign valid=(xp>=0)&&(xp<ONE);
 wire [W:0] acc={1'b0,v}+{1'b0,xp[W-1:0]};
 assign bit_out=valid && acc[W];
 assign v_next=valid?acc[W-1:0]:v;
 // For legal |d|<=2^(W-2), output is representable. Wider d must be rejected.
 assign corrected_sample=valid?((bit_out?ONE:-ONE)-(dw<<<1)):0;
endmodule

module static_frontend #(parameter W=8)(
 input clk,load,sample_en,
 input [W-1:0] phase_seed,x, input signed [W:0] offset_seed,
 output reg bit_out, sample_valid, fault,
 output reg signed [W+1:0] corrected_sample
);
 reg [W-1:0] phase;
 reg signed [W:0] d;
 wire vld,one;
 wire [W-1:0] nxt;
 wire signed [W+1:0] corrected;
 localparam signed [W:0] LIM={3'b001,{(W-2){1'b0}}}; // 2^(W-2)
 wire safe=(d>=-LIM)&&(d<=LIM);
 static_step #(W) step(.x(x),.v(phase),.d(d),.valid(vld),.bit_out(one),
                       .v_next(nxt),.corrected_sample(corrected));
 always @(posedge clk) begin
   sample_valid<=1'b0;
   if(load) begin
     d<=offset_seed;phase<=phase_seed;bit_out<=0;corrected_sample<=0;fault<=0;
   end else if(sample_en) begin
     if(vld && safe) begin
       phase<=nxt;bit_out<=one;corrected_sample<=corrected;sample_valid<=1;
     end else begin
       fault<=1; // sticky; invalid samples do not change the state
     end
   end
 end
endmodule
