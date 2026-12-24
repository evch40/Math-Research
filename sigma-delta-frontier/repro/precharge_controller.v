// Static-offset DAC *index* controller; does not implement a DAC or analog state.
// Requirements: 2 <= K <= 2^W, 2 <= W <= 20. A code is sampled only when step.
// After an accepted load, consume exactly B warmup codes then the held code.
module precharge_controller #(parameter integer W=8,parameter integer K=17,
 parameter integer CW=(K<=2?1:$clog2(K)))(
 input clk,load,step,input [W-1:0] phase_draw,input [CW-1:0] hold_draw,
 output [CW-1:0] code,output warm,output reg fault
);
 localparam integer J=1<<W;
 localparam integer B=(J-1+K-2)/(K-1);
 localparam integer BW=(B<=1?1:$clog2(B+1));
 localparam [W-1:0] MAXCODE=K-1;
 reg [W-1:0] remaining_sum;
 reg [BW-1:0] ticks;
 reg [CW-1:0] held;
 wire [W-1:0] take=(remaining_sum<MAXCODE)?remaining_sum:MAXCODE;
 assign warm=(ticks!=0) && !fault;
 assign code=fault?0:(warm?take[CW-1:0]:held);
 always @(posedge clk) begin
   if(load) begin remaining_sum<=phase_draw;ticks<=B;held<=hold_draw;fault<=(hold_draw>=K);end
   else if(step && warm) begin remaining_sum<=remaining_sum-take;ticks<=ticks-1'b1; end
 end
endmodule
